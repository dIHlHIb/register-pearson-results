import JoinCost
import Gain
namespace RegisterLimit.Binary
open UniqueSum UniqueSum.Group
open RegisterLower (Code msg Inputs)
open Counting (count)
open Weighted
attribute [local instance] small laneGroup dualGroup
variable {B N D t k J i j : Nat} {e : Code (Dual J)} {x : Inputs}

open Slope.Grid Readout Readout.Cut
open RegisterLower (Fits least)
variable {w : Nat → Mask} {dec : Dual J → Nat} {a b : Nat}
variable {n : Nat → Nat}

/-- No bit mask is prescribed. Only the final function determines the classes. -/
def FreeLabels (J t D S : Nat) :=
  ∃ (e : Code (Dual J)) (dec : Dual J → Nat) (n : Nat → Nat),
    Register.Works t 255 D e dec ∧ (∀ i, i<t → Covers t e dec i (n i)) ∧ count t n≤S

theorem freeLower {e : Code (Dual 10)} {dec : Dual 10 → Nat}
    (fit : Register.Works 256 255 6527 e dec)
    (cover : ∀ i, i<256 → Covers 256 e dec i (n i)) : 1282≤count 256 n := by
  apply Nat.le_of_not_gt;intro l
  obtain ⟨_,r,p⟩ := fourPatterns fit (by decide) cover (by omega)
  obtain ⟨g,h,_,c⟩ := coarsen (freeReads e dec 256) fit
  have A (i : Nat) (v : i<256) : Few (asRow (g i)) (n i) := by
    obtain ⟨z,u,w⟩ := cover i v
    refine ⟨z,u,?_⟩
    intro x y a b k
    have := c i x y a b (w _ _ a b k)
    simp [asRow,this]
  have W := realWindow (Q:=64) (B:=13054) (by decide) h (by decide)
  exact noPile ⟨asLen _ _,_,W⟩ (pileRows r A) p

/-- Exact cost after only minimizing worst-case error. -/
theorem freeExact (S : Nat) : FreeLabels 10 256 6527 S ↔ 1282≤S := by
  constructor
  · rintro ⟨e,d,n,h,c,r⟩
    exact Nat.le_trans (freeLower h c) r
  intro l
  obtain ⟨e,d,n,h,c,r⟩ := gainJoint (J:=10) (t:=256) (D:=6527) (by decide) (by decide) (by decide)
  exact ⟨e,d,n,h,c,by omega⟩

/-- The two secondary objectives cannot be minimized simultaneously. -/
theorem freeConflict (S : Nat) :
    (FreeLabels 10 256 6527 S ∧ ¬ WithinLabels 10 256 6527 S) ↔ S=1282 := by
  have w : WithinLabels 10 256 6527 S ↔ 1283≤S :=
    exactLabels (k:=8) (D:=6527) (by decide) (by decide) S
  rw [freeExact,w];omega

#print axioms freeLower
#print axioms freeExact
#print axioms freeConflict
end RegisterLimit.Binary
