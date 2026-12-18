import FiberLanes
namespace RegisterLimit.Binary
open UniqueSum UniqueSum.Group
open RegisterLower (Code msg)
open Counting (count)
open Weighted
variable {G H : Type} [Group G] [Group H] {B N D t k J b : Nat} {L : List Nat}

/-- In a group of order 8t, having exponent 4t is equivalent to the
    two-lane decomposition at issue. -/
theorem highExponent (size : sizeOfGroup G=2^(k+3)) :
    Exponent G (2^(k+2)) ↔ Model (All G) (layout [k+2,1]) := by
  constructor
  · intro p
    obtain ⟨a,l,_,q,u,_,e,r⟩ := mainLane size (by omega)
    have w := Nat.dvd_antisymm (e.2.2 _ p.2.1) (p.2.2 _ e.2.1)
    have z : a=k+2 := by
      apply Nat.le_antisymm
      · exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (Nat.le_of_eq w)
      exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (Nat.le_of_eq w.symm)
    have y : l=[1] := by
      match l with
      | [] => simp at q;omega
      | [j] => simp at q;congr 2;omega
      | i::j::t =>
        have := u i (by simp);have := u j (by simp)
        simp only [List.sum_cons] at q;omega
    rwa [z,y] at r
  intro r
  exact r.exponent (firstLane (a:=k+2) (L:=[1]) (by simp)).2

theorem smallerExponent (size : sizeOfGroup G=2^(k+3)) (nc : Noncyclic G)
    (big : 8≤k) (lo : ¬Exponent G (2^(k+2))) (ok : Achieves G (2^k) 255 D) :
    85*2^k≤2*D+176 := by
  obtain ⟨a,l,_,q,_,v,e,r⟩ := mainLane size (by omega)
  have h := halfIndex e nc
  rw [size,show k+3=(k+2)+1 by omega,Nat.pow_succ'] at h
  have : a≤k+2 := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (by omega)
  have : a≠k+2 := fun x => lo (x ▸ e)
  exact secondBound big q v (by omega) ((r.equivalent _ _ _).mp ok)

/-- A classification even for arbitrary decoder-free diameter budgets in
    a linear neighborhood of the optimum. -/
theorem fiberClass (size : sizeOfGroup G=2^(k+3)) (nc : Noncyclic G)
    (big : 8≤k) (cut : B+177<85*2^k) :
    FiberBound G (2^k) 255 B ↔ Exponent G (2^(k+2)) ∧ 51*2^k≤B+2 := by
  letI := (layout [k+2,1]).group
  constructor
  · intro h
    by_cases u : Exponent G (2^(k+2))
    · exact ⟨u,pairDiameter big (h.move ((highExponent size).mp u).both.2)⟩
    have := smallerExponent size nc big u (D:=(B+1)/2) (h.decode (by omega))
    omega
  rintro ⟨u,p⟩
  exact ((laneDiameterExact big).mpr p).move ((highExponent size).mp u).both.1

theorem errorClass (size : sizeOfGroup G=2^(k+3)) (nc : Noncyclic G)
    (big : 8≤k) (cut : 2*D+176<85*2^k) :
    Achieves G (2^k) 255 D ↔ Exponent G (2^(k+2)) ∧ 51*2^k≤2*D+2 := by
  have n : 2^k=2*2^(k-1) := by
    rw [←Nat.pow_succ',show (k-1).succ=k by omega]
  rw [←fiberEven]
  exact fiberClass size nc big (by omega)

#print axioms errorClass
end RegisterLimit.Binary
