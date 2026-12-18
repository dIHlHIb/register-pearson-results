import ProfileLimit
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

theorem fiveBits {n : Nat → Nat} (u : Reads t w e dec) (fit : Register.Works t 255 D e dec)
    (cover : ∀ i, i<t → Covers t e dec i (n i)) (slots : count t n≤5*t) (err : 2*D≤51*t) :
    ∀ i, i<t → ∀ j, 2≤j → j<8 → w i j=true := by
  intro i h j l v
  obtain ⟨m,k⟩ := (localSum u fit cover).2 (by omega) i h
  have Y := cover i h
  rw [m] at Y
  obtain ⟨f,p,q⟩ := Y
  apply Classical.byContradiction;intro no
  have A (x : Nat) (d : edge x j) : profile t e dec i x=profile t e dec i (x+2^j) :=
    Classical.byContradiction fun y => no (mustRead (bitProfile u i) d y)
  by_cases g : 6≤j
  · have B : edge 0 j ∧ 52≤2^j := by
      rcases show j=6 ∨ j=7 by omega with rfl|rfl <;> decide
    have := k _ _ B.1.1 (by decide) (A _ B.1).symm
    omega
  have z : (∀ a : Fin 6, edge (lowPoint j 4 a) j) ∧
      (∀ a b : Fin 6, b.val<a.val → lowPoint j 4 b+52≤lowPoint j 4 a+2^j) := by
    rcases show j=2 ∨ j=3 ∨ j=4 ∨ j=5 by omega with rfl|rfl|rfl|rfl <;> decide
  have E (a : Nat) (r : a<6) : edge (lowPoint j 4 a) j := z.1 ⟨a,r⟩
  have W (a : Nat) (r : a<6) : lowPoint j 4 a≤255 := Nat.le_trans (Nat.le_add_right ..) (E _ r).1
  have D (a b : Nat) (r : a<6) (s : b<6) (y : f (lowPoint j 4 a)=f (lowPoint j 4 b)) : a≤b := by
    apply Nat.le_of_not_gt;intro o
    have H : lowPoint j 4 b+52≤lowPoint j 4 a+2^j := z.2 ⟨a,r⟩ ⟨b,s⟩ o
    have V := k _ _ (E a r).1 (W b s) ((A _ (E a r)).symm.trans (q _ _ (W a r) (W b s) y))
    omega
  have := lineCount (m:=6) (fun x => f (lowPoint j 4 x)) (fun x r => p _ (W x r))
    (fun _ _ r s y => Nat.le_antisymm (D _ _ r s y) (D _ _ s r y.symm))
  omega

#print axioms fiveBits
end RegisterLimit.Binary
