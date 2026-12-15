import WeightWide
import LayoutRank
namespace RegisterLimit.Weighted
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero cancel)
open Slope (mul mul_add delta delta_eq delta_spec)
variable {G : Type} [Group G] {g h x : G} {F Q : G → Bool} {j k m n w b r : Nat}

variable {D : Nat} {L : List Nat}

theorem priceNine : ∀ i, 129≤clipped 255 3 i+22*i := by
  intro i
  by_cases le : i<6
  · exact (show ∀ i : Fin 6, 129≤clipped 255 3 i.val+22*i.val by decide) ⟨i,le⟩
  omega

theorem priceEight : ∀ i, 170≤clipped 255 2 i+43*i := by
  intro i
  by_cases le : i<4
  · exact (show ∀ i : Fin 4, 170≤clipped 255 2 i.val+43*i.val by decide) ⟨i,le⟩
  omega

theorem slotCap (l : List Nat) : slots l≤2^l.sum-1 := by
  induction l with
  | nil => simp [slots]
  | cons a l ih =>
    have e := costShift (show 0≤a by omega) l.sum
    rw [Nat.zero_add l.sum] at e
    rw [show slots (a::l)=2^a-1+slots l by rfl,List.sum_cons]
    omega

theorem nineCap (total : L.sum≤2) (ok : LaneWorks (9::L) 256 255 D) : 10792≤D := by
  have m := Nat.pow_le_pow_right (show 0<2 by decide) total
  have e := slotCap L
  have s := laneLower priceNine ok
  omega

theorem eightCap (total : L.sum≤3) (ok : LaneWorks (8::L) 256 255 D) : 15977≤D := by
  have m := Nat.pow_le_pow_right (show 0<2 by decide) total
  have e := slotCap L
  have s := laneLower priceEight ok
  omega

theorem sevenCap (total : L.sum≤11) (small : ∀ a∈L, a≤7)
    (ok : LaneWorks L 256 255 D) : 23552≤D := by
  obtain ⟨_,q,v,e,u,c⟩ := slotRange (by decide : 0<7) small
  have le : slots L≤142 := by
    by_cases z : q=0
    · have := Nat.pow_le_pow_right (show 0<2 by decide) (show v≤6 by omega)
      omega
    have := Nat.pow_le_pow_right (show 0<2 by decide) (show v≤4 by omega)
    omega
  have t := (laneExact L (by omega : slots L≤256)).mp ok
  unfold slack at t;omega

theorem bestSplit (total : b+L.sum=11) (pos : ∀ a∈L,0<a)
    (maximal : ∀ a∈L,a≤b) (split : b≤10) (ok : LaneWorks (b::L) 256 255 D) :
    (b=10 ∧ L=[1] ∧ 6518≤D) ∨ 10792≤D := by
  by_cases ten : b=10
  · subst b
    have z : L=[1] := by
      cases L with
      | nil => simp at total
      | cons a l =>
        have p := pos a (by simp)
        rw [List.sum_cons] at total
        cases l with
        | nil => simp at total;congr 2;omega
        | cons v l =>
          have := pos v (by simp)
          rw [List.sum_cons] at total
          omega
    subst L;exact .inl ⟨rfl,rfl,tenOneBand ok⟩
  right
  by_cases nine : b=9
  · subst b;exact nineCap (by omega) ok
  by_cases eight : b=8
  · subst b;have := eightCap (by omega) ok;omega
  have all : ∀ a∈b::L, a≤7 := by
    intro a h
    rcases List.mem_cons.mp h with rfl|h
    · omega
    have := maximal _ h;omega
  have := sevenCap (by rw [List.sum_cons,total];exact Nat.le_refl _) all ok
  omega

#print axioms priceNine
#print axioms priceEight
#print axioms nineCap
#print axioms eightCap
#print axioms sevenCap
#print axioms bestSplit

end RegisterLimit.Weighted
