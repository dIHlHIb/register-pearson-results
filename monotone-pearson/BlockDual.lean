import MotifPattern
namespace TripleSearch.Frame
open BlockError Coherent CorrelationKernel
open Ledger MarginRaw PatternBound Trace
open Universal


def OrthoFamily (m n : Nat) (X : Nat → Seq) (a : Int) :=
  ∀ i j, i<n → j<n →
  total m (fun k => X k i*X k j) = if j=i then a else 0

theorem averageSquare {m n : Nat} {X : Nat → Seq} {a : Int}
    (o : OrthoFamily m n X a) (f : Seq) :
    total m (fun k => sq (fun j => Universal.inner f (X j) n) k)=
      a*Universal.energy f n := by
  let R := fun i k => X k i
  change Universal.inner (combine R f n) (combine R f n) m=_
  rw [Universal.transfer,Universal.energy,←PatternBound.left]
  apply congrSum;intro j hj
  change f j*Universal.inner (R j) (combine R f n) m=a*(f j*f j)
  rw [Universal.symm,Universal.transfer]
  have t : Universal.inner f (fun i => Universal.inner (R i) (R j) m) n=f j*a := by
    rw [←Universal.single f n j hj]
    apply congrSum;intro i hi
    change f i*Universal.inner (R i) (R j) m=_
    rw [Universal.symm];unfold Universal.inner R
    rw [o j i hj hi]
  rw [t];ac_rfl

/-- Summing phases and block signs turns sign-text tests into
    the full cyclic row energy. Inputs may be padded with zeros. -/
theorem phaseEnergy {m n : Nat} {X : Nat → Seq} {a : Int}
    (o : OrthoFamily m n X a) (p : ∀ k, k<m → PeriodicAt n (X k))
    (r : Motif) (u : r.genuine) (l : ∀ k, k<m → Lone (X k) r.bits.length) :
    ∃ Z : Nat → Seq, (∀ k, k<m → signs (Z k)) ∧
      ∀ f, PeriodicAt n f →
        total m (sq (fun k => Universal.inner f (tapSum r.lines.flatten (Z k)) n)) =
          a*Universal.energy (tapSum r.coeff f) n := by
  let d := r.lines.flatten.length-1+(r.bits.length-1)
  let Y := fun k => shift (X k) d
  let Z := fun k => tapSum r.bits.reverse (X k)
  refine ⟨Z,?_,?_⟩
  · intro k h
    exact (realizeMotif r u (f:=fun _ => 0) (by intro i;rfl) (p k h) (l k h)).1
  intro f g
  let v := tapSum r.coeff f
  have h : total m (sq (fun k => Universal.inner v (Y k) n)) =
      a*Universal.energy v n := by
    have b : OrthoFamily m n Y a := by
      intro i j hi hj
      have t (i : Nat) (k : Nat) (q : k<m) :
          Y k i=X k ((d+i)%n) := by
        unfold Y shift
        generalize d+i=s
        induction s using Nat.strongRecOn with
        | ind s ih =>
          by_cases c : s<n
          · rw [Nat.mod_eq_of_lt c]
          have g := ih (s-n) (by omega)
          rw [←Nat.mod_eq_sub_mod (by omega : n≤s)] at g
          rw [←g,←p k q (s-n),Nat.sub_add_cancel (by omega)]
      rw [congrSum m _ (fun k => X k ((d+i)%n)*X k ((d+j)%n))
           (by intro k q;rw [t i k q,t j k q]),o _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))]
      have eq : (d+j)%n=(d+i)%n ↔ j=i := by
        rw [Nat.add_mod,Nat.add_mod d i,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj]
        have c := Nat.mod_lt d (show 0<n by omega)
        by_cases a : d%n+j<n
        · rw [Nat.mod_eq_of_lt a]
          by_cases b : d%n+i<n
          · rw [Nat.mod_eq_of_lt b];omega
          rw [Nat.mod_eq_sub_mod (by omega : n≤d%n+i),Nat.mod_eq_of_lt (by omega : d%n+i-n<n)];omega
        rw [Nat.mod_eq_sub_mod (by omega : n≤d%n+j),Nat.mod_eq_of_lt (by omega : d%n+j-n<n)]
        by_cases b : d%n+i<n
        · rw [Nat.mod_eq_of_lt b];omega
        rw [Nat.mod_eq_sub_mod (by omega : n≤d%n+i),Nat.mod_eq_of_lt (by omega : d%n+i-n<n)];omega
      simp only [eq]
    exact averageSquare b v
  change _=a*Universal.energy v n
  rw [←h];apply congrSum;intro k q
  have e : Universal.inner f (tapSum r.lines.flatten (Z k)) n=
      Universal.inner v (Y k) n := (realizeMotif r u g (p k q) (l k q)).2
  unfold sq;dsimp only;rw [e]

#print axioms averageSquare
#print axioms phaseEnergy
end TripleSearch.Frame
