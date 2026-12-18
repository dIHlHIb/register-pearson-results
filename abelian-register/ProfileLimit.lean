import ProfileSpan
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

theorem bonusSmall {z : Nat → Nat} (i : Nat) (l : i<t) : z i≤count t z := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [count];by_cases v : i=t
    · subst i;omega
    have := ih (by omega);omega

theorem localSum (u : Reads t w e dec) (fit : Register.Works t 255 D e dec)
    (cover : ∀ i, i<t → Covers t e dec i (n i)) :
    101*t≤2*D+10*count t n ∧
      (2*D+10*count t n≤101*t → ∀ i, i<t → n i=5 ∧
        ∀ a b, a≤255 → b≤255 → profile t e dec i a=profile t e dec i b → a≤b+51) := by
  classical
  obtain ⟨g,f,_,c⟩ := coarsen u fit
  let P (i : Nat) := ∃ x y, x≤255 ∧ y≤255 ∧ g i x=g i y ∧ 102+y≤x+10*n i
  let z i := if P i then 1 else 0
  have A (i : Nat) (h : i<t) :
      ∃ x y, x≤255 ∧ y≤255 ∧ g i x=g i y ∧ 101+(if n i=5 then 0 else 1)+y≤x+10*n i := by
    obtain ⟨q,r,m⟩ := cover i h
    obtain ⟨x,y,l,u,v,k⟩ := spanPair q r
    exact ⟨_,_,l,u,c _ _ _ l u (m _ _ l u v),k⟩
  have B (i : Nat) (h : i<t) : pairBound n z g i := by
    unfold pairBound z;split
    · assumption
    obtain ⟨x,y,l,u,v,k⟩ := A i h
    exact ⟨_,_,l,u,v,by omega⟩
  obtain ⟨x,y,l,r,q,k⟩ := addSpan B
  have F := f x l
  have G := f y r
  rw [q] at F
  refine ⟨by omega,?_⟩
  intro b i m
  have H := bonusSmall (z:=z) i m
  have V : ¬P i := by intro E;have : z i=1 := if_pos E;omega
  have N : n i=5 := by
    apply Classical.byContradiction;intro a
    obtain ⟨x,y,l,u,v,r⟩ := A i m
    rw [if_neg a] at r
    exact V ⟨_,_,l,u,v,r⟩
  refine ⟨N,?_⟩
  intro a b l u r
  exact Nat.le_of_not_gt fun q => V ⟨_,_,l,u,c i _ _ l u r,by omega⟩

#print axioms localSum
end RegisterLimit.Binary
