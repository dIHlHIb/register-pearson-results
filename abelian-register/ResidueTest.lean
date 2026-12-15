import ResidueRaw
namespace RegisterLimit.Weighted
open UniqueSum UniqueSum.Group
open RegisterLower (Code msg)
open Slope (mul delta delta_eq)
attribute [local instance] large small double
variable {e : Code Pair10} {dec : Pair10 → Nat} {D t w : Nat}
open Readout
variable {s : List Row} {d : Decoder}

/-- The code rows are numbered from the last to the first.
    Only byte arguments enter these four tests. -/
theorem residueTests (n : s.length=256) (p : Fits s d D) (win : D≤6526) :
    failures 3 (program s) 256≤16 ∧ failures 5 (program s) 256≤36 ∧
    wideCount 3 (program s)≤1 ∧ wideCount 7 (program s)≤5 := by
  have q := compile p
  rw [n] at q
  have v := fixedTableBound q
  have a := wideBound (w:=3) q (.inl rfl)
  have b := wideBound (w:=7) q (.inr rfl)
  omega

theorem gradedBound (n : s.length=256) (p : Fits s d D) (k : Level w)
    (q : Nat → Nat) (test : ∀ i, i<256 → Witness w (q i) (program s i)) :
    13066+Counting.count 256 q≤2*D+10*w := by
  have u := compile p
  rw [n] at u
  exact sumLower u q k test

theorem redesign {f g : Row} (n : s.length=254) (p : Fits (f::g::s) d D) (win : D≤6526) :
    127≤missing TenCells s ∧
    (failures 3 (program (f::g::s)) 256≤16 ∧ failures 5 (program (f::g::s)) 256≤36 ∧
      wideCount 3 (program (f::g::s))≤1 ∧ wideCount 7 (program (f::g::s))≤5) :=
  ⟨atLeast127 n p win,residueTests (by simp [n]) p win⟩
#print axioms residueTests
#print axioms gradedBound
#print axioms redesign
end RegisterLimit.Weighted
