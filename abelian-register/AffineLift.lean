import DetUpper

/-! For an accurately decoded register with a nonnegative affine readout,
the residue-valued observation has an ordinary additive lift. -/
namespace AffineLift
open Counting

abbrev Input := Nat → Nat
private def prefixInput (k : Nat) (x : Input) : Input := fun i => if i<k then x i else 0
private def singleInput (k v : Nat) : Input := fun i => if i=k then v else 0
private def obs (t M : Nat) (enc : Nat → Nat → Nat) (x : Input) :=
  (count t (fun i => enc i (x i))) % M

private theorem sumCongr (t : Nat) (f g : Nat → Nat) (eq : ∀ i, i<t → f i=g i) :
    count t f=count t g := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [count,count,ih (fun i hi => eq i (by omega)),eq t (by omega)]

private theorem exchange (t k : Nat) (x : Input) (enc : Nat → Nat → Nat) :
    count t (fun i => enc i (prefixInput k x i)) +
      count t (fun i => enc i (singleInput k (x k) i)) =
    count t (fun i => enc i (prefixInput (k+1) x i)) + count t (fun i => enc i 0) := by
  rw [← Counting.add,← Counting.add]
  apply sumCongr
  intro i _
  by_cases before : i<k
  · simp [prefixInput,singleInput,before,show i≠k by omega,show i<k+1 by omega]
  by_cases equal : i=k
  · subst i; simp [prefixInput,singleInput,Nat.add_comm]
  · simp [prefixInput,singleInput,before,equal,show ¬ i<k+1 by omega]

private theorem rigid (u v g M slack : Nat) (cong : u%M=v%M) (range : slack<g*M)
    (uv : g*u ≤ g*v+slack) (vu : g*v≤g*u+slack) : u=v := by
  have du := Nat.mod_add_div u M
  have dv := Nat.mod_add_div v M
  have liftStep (i j : Nat) (p : i/M<j/M) (ij : i%M=j%M) : i+M≤j := by
    have mul := Nat.mul_le_mul_left M (show i/M+1≤j/M by omega)
    rw [Nat.mul_add,Nat.mul_one] at mul
    have := Nat.mod_add_div i M
    have := Nat.mod_add_div j M
    omega
  by_cases lt : u/M<v/M
  · have h := Nat.mul_le_mul_left g (liftStep u v lt cong)
    rw [Nat.mul_add] at h
    omega
  by_cases gt : v/M<u/M
  · have h := Nat.mul_le_mul_left g (liftStep v u gt cong.symm)
    rw [Nat.mul_add] at h
    omega
  have eq : u/M=v/M := by omega
  rw [eq,cong] at du
  omega

theorem lift (t n D M g b : Nat) (hp : 0<M) (big : 6*D<t*n)
    (enc : Nat → Nat → Nat) (ok : DetUpper.Works t n D M enc (fun y => g*y+b)) :
    (4*D<g*M) ∧ ∃ (f : Nat → Nat → Nat) (k : Nat),
    ∀ x : Nat → Nat, (∀ i, i<t → x i≤n) →
      (Counting.count t (fun i => enc i (x i)))%M+k =
      Counting.count t (fun i => f i (x i)) + ((Counting.count t (fun i => enc i 0))%M) := by
  let R := obs t M enc
  let o : Input := fun _ => 0
  let base := R o
  let f := fun i v => R (singleInput i v)
  have signed (x : Input) (fit : ∀ i, i<t → x i≤n) :
      count t x ≤ g*(R x)+b+D ∧ g*(R x)+b≤count t x+D := ok x fit
  have emptyFit (i : Nat) (_ : i<t) : o i ≤ n := Nat.zero_le _
  have empty := signed o emptyFit
  have countZero : count t o=0 := by simp [o,Counting.const]
  rw [countZero,Nat.zero_add] at empty
  have top := (signed (fun _ => n) (fun _ _ => Nat.le_refl _)).1
  rw [Counting.const] at top
  have gt : R (fun _ => n)<M := Nat.mod_lt _ hp
  have lim := Nat.mul_le_mul_left g (Nat.le_of_lt gt)
  have width : 4*D<g*M := by omega
  refine ⟨width,f,t*base,?_⟩
  intro x fit
  have px (k i : Nat) (_ : i<t) : prefixInput k x i≤n := by
    unfold prefixInput
    split
    · apply fit; assumption
    · omega
  have sx (k : Nat) (hk : k<t) (i : Nat) (_ : i<t) : singleInput k (x k) i≤n := by
    unfold singleInput
    split
    · exact fit k hk
    · omega
  have addOne (k : Nat) (hk : k<t) :
      R (prefixInput k x)+f k (x k)=R (prefixInput (k+1) x)+base := by
    let P := prefixInput k x
    let S := singleInput k (x k)
    let N := prefixInput (k+1) x
    have c : (R P+R S)%M=(R N+R o)%M := by
      change ((_ % M)+(_ % M))%M = ((_ % M)+(_ % M))%M
      rw [← Nat.add_mod,← Nat.add_mod,exchange t k x enc]
    have e : count t P + count t S = count t N + count t o := exchange t k x (fun _ a => a)
    have wP := signed P (px k)
    have wS := signed S (sx k hk)
    have wN := signed N (px (k+1))
    have wO := signed o emptyFit
    apply rigid (R P+R S) (R N+R o) g M (4*D) c width
    · rw [Nat.mul_add,Nat.mul_add]; omega
    · rw [Nat.mul_add,Nat.mul_add]; omega
  have chain (k : Nat) (hk : k≤t) :
      R (prefixInput k x)+k*base=count k (fun i => f i (x i))+base := by
    induction k with
    | zero =>
      have e : prefixInput 0 x=o := by funext i; simp [prefixInput,o]
      simp [e,base,count]
    | succ k ih =>
      have prev := ih (by omega)
      have next := addOne k (by omega)
      rw [Nat.succ_mul,count]
      omega
  have done := chain t (Nat.le_refl _)
  have same : R (prefixInput t x)=R x := by
    apply congrArg (fun a => a%M)
    apply sumCongr
    intro i hi
    simp [prefixInput,hi]
  rw [same] at done
  exact done

#print axioms lift
end AffineLift
