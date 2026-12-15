import TripleBits
namespace TripleSearch

open Coherent CorrelationKernel PatternBound Carrier MarginRaw PieceSigns BlockError

/-- num/den is six times the squared norm of the projected integer gradient. -/
def fee (x : Nat → Bool) (n : Nat) (num den : Int) :=
  0<den ∧
    if n=1 then num=6*(gradient x 0*gradient x 0)*den
    else
      let s := total n (gradient x)
      let t := rising (gradient x) n
      let k := (n:Int)*n-1
      num*((n:Int)*k)=(6*(s*s)*k+18*(t*t))*den

theorem feeBound (x : Nat → Bool) (n : Nat) (pos : 0<n) (num den : Int)
    (h : fee x n num den) : num ≤ price x n*den := by
  obtain ⟨d,f⟩ := h
  by_cases e : n=1
  · subst n
    rw [if_pos rfl] at f
    rw [f]
    exact Int.mul_le_mul_of_nonneg_right (lengthOne x) (by omega)
  rw [if_neg e] at f
  obtain ⟨l,rfl⟩ : ∃ l, n=l+2 := ⟨n-2,by omega⟩
  let m : Int := (l+2:Nat)
  let k := m*m-1
  have mp : 2≤m := by unfold m; omega
  have ms := Int.mul_self_le_mul_self (show (0:Int)≤2 by decide) mp
  have kp : 0<k := by unfold k; omega
  have a := Int.mul_le_mul_of_nonneg_right (completeCost x l) (Int.le_of_lt d)
  dsimp only at f
  rw [←f] at a
  rw [show price x (l+2)*m*k*den=price x (l+2)*den*(m*k) by ac_rfl] at a
  exact Int.le_of_mul_le_mul_right a (Int.mul_pos (by omega) kp)

/-- The common denominator can be any multiple of the piece denominators. -/
inductive Ledger (den : Int) : (Nat → Bool) → Nat → Nat → Int → Prop where
  | nil (x : Nat → Bool) : Ledger den x 0 0 0
  | cons {x : Nat → Bool} {m n s : Nat} {f g : Int} :
      0<m → fee x m f den →
      Ledger den (fun j => x (m+j)) n s g →
      Ledger den x (m+n) (s+1) (f+g)

def change (x : Nat → Bool) (i : Nat) := bit (x i != x (i+1))

theorem ledgerBound {x : Nat → Bool} {W s : Nat} {F D : Int} (h : Ledger D x W s F) :
    F ≤ 9333744000000*(s:Int)*D + 2777767920258*((change x 0-change x W)*D) := by
  induction h with
  | nil x => simp
  | @cons x m n s f g p fee rest ih =>
    have b := feeBound x m p f _ fee
    rw [price,coefficient] at b
    change f ≤ (9333744000000+2777767920258*(change x 0-change x m))*D at b
    have r : g ≤ 9333744000000*(s:Int)*D +
        2777767920258*((change x m-change x (m+n))*D) := by
      simpa only [change,Nat.add_assoc,Nat.add_zero] using ih
    simp only [Int.natCast_add,Int.natCast_one,Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,
      Int.mul_one,Int.mul_assoc] at b r ⊢
    omega

theorem projection {x : Nat → Bool} {W s : Nat} {F D : Int} (d : 0<D)
    (h : Ledger D x W s F) :
    F ≤ (9333744000000*(s:Int)+2777772000000)*D := by
  have p := ledgerBound h
  have u : change x 0-change x W≤1 := by
    unfold change
    cases x 0 <;> cases x (0+1) <;> cases x W <;> cases x (W+1) <;> decide
  have v := Int.mul_le_mul_of_nonneg_right u (Int.le_of_lt d)
  rw [Int.one_mul] at v
  rw [Int.add_mul]; omega

#print axioms feeBound
#print axioms ledgerBound
#print axioms projection
end TripleSearch
