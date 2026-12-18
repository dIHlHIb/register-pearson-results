import FiberPair
namespace RegisterLimit.Binary
open UniqueSum UniqueSum.Group
open RegisterLower (Code msg)
open Counting (count)
open Weighted
variable {G H : Type} [Group G] [Group H] {B N D t k J b : Nat} {L : List Nat}

theorem laneAttain (big : 8≤k) (cost : 51*2^k≤2*D+2) :
    LaneWorks [k+2,1] (2^k) 255 D := by
  have := Nat.pow_le_pow_right (by decide : 0<2) big
  have e : 2^(k+2)=4*2^k := Readout.widePower rfl 2
  exact mixedLanes (v:=51) (u:=3) (c:=4) (r:=1) (p:=2) (A:=50) (B:=51)
    (by decide) (by decide) (by omega) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by omega) (by omega)

theorem laneDiameterExact (big : 8≤k) :
    @FiberBound (layout [k+2,1]).carrier (layout [k+2,1]).group (2^k) 255 B
      ↔ 51*2^k≤B+2 := by
  refine ⟨pairDiameter big,?_⟩
  intro c
  have n : 2^k=2*2^(k-1) := by
    rw [←Nat.pow_succ',show (k-1).succ=k by omega]
  letI := (layout [k+2,1]).group
  exact fiberOfWorks (D:=B/2) (laneAttain big (by omega)) (by omega)

theorem smallSlots (big : 8≤k) (total : L.sum=k+3) (small : ∀ a∈L, a≤k-1) :
    slots L≤2^k := by
  obtain ⟨_,q,v,e,u,c⟩ := slotRange (by omega : 0<k-1) small
  have n : 2^k=2*2^(k-1) := by
    rw [←Nat.pow_succ',show (k-1).succ=k by omega]
  have l := Nat.pow_le_pow_right (by decide : 0<2) (show 7≤k-1 by omega)
  match q with
  | 0 => simp at e;omega
  | 1 =>
    rw [Nat.one_mul] at c e
    have := Nat.pow_le_pow_right (by decide : 0<2) (show v≤4 by omega)
    omega
  | q+2 =>
    have := Nat.mul_le_mul_right (k-1) (show 2≤q+2 by omega)
    omega

/-- Every split with a shorter first lane pays a linear penalty. -/
theorem secondBound (big : 8≤k) (total : b+L.sum=k+3) (maximal : ∀ i∈L, i≤b)
    (small : b≤k+1) (ok : LaneWorks (b::L) (2^k) 255 D) :
    85*2^k≤2*D+176 := by
  have m := Nat.pow_le_pow_right (by decide : 0<2) big
  have v := slotCap L
  by_cases a : b=k+1
  · subst b
    have := Nat.pow_le_pow_right (by decide : 0<2) (show L.sum≤2 by omega)
    have w := laneLower priceNine ok
    rw [Nat.pow_succ] at w;omega
  by_cases u : b=k
  · subst b
    have := Nat.pow_le_pow_right (by decide : 0<2) (show L.sum≤3 by omega)
    have w := laneLower priceEight ok
    omega
  have e := smallSlots (L:=b::L) big (by rw [List.sum_cons,total]) (by
    intro j p
    rcases List.mem_cons.mp p with rfl|p
    · omega
    have := maximal _ p;omega)
  have w := (laneExact _ e).mp ok
  unfold slack at w;omega

#print axioms secondBound
end RegisterLimit.Binary
