import Savings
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

/-- Count omissions below seven only on five-class rows. A row using
    all eight bits cannot compensate for another row using six. -/
def shortfall (w : Nat → Mask) (n : Nat → Nat) (t : Nat) :=
  count t (fun i => if n i=5 then 7-costBits (w i) else 0)

theorem tabulate (h : ∀ i, i<t → Few (asRow (e i)) (n i))
    (a : ∀ i, LocalBits (w i) (e i)) (hi : ∀ i, i<t → w i 6=true ∧ w i 7=true) :
    Census (asList e t) ((count t n:Int)-5*t) (shortfall w n t) (∀ i, i<t → 5≤n i) := by
  unfold shortfall
  induction t with
  | zero => exact ⟨[],[],0,0,0,List.Perm.refl _,by simp [count];exact Rated.nil,
      by simp,.nil,by simp [count],by simp⟩
  | succ t ih =>
    obtain ⟨u,v,h',w',m,e',r,p,U,b,g⟩ :=
      ih (fun i u => h i (by omega)) (fun i l => hi i (by omega))
    have A := h t (by omega)
    obtain ⟨Y,Z⟩ := hi t (by omega)
    rw [asList,count,count]
    by_cases k : n t=5
    · rw [k] at A
      refine ⟨u,asRow (e t)::v,h',w',_,List.perm_middle.trans (e'.cons _),?_,?_,
        .cons (localSaving A (a _) Y Z) U,by rw [if_pos k];omega,?_⟩
      · rw [show (↑(count t n+n t):Int)-5*↑(t+1)=(count t n:Int)-5*t by omega];exact r
      · intro f l
        rcases List.mem_cons.mp l with rfl|l
        · exact A
        exact p _ l
      intro E i j
      by_cases l : i=t
      · subst i;omega
      exact g E i (by omega)
    have R := Rated.cons k A r
    refine ⟨asRow (e t)::u,v,h'+Cut.high (n t),w'+Cut.credit (n t),_,e'.cons _,?_,p,U,?_,?_⟩
    · rw [show (↑(count t n+n t):Int)-5*↑(t+1)=(count t n:Int)-5*t+((n t:Int)-5) by omega]
      exact R
    · rw [if_neg k];omega
    intro E i j
    have := r.creditFloor
    have G : w'=2*h' ∧ 5≤n t := by
      unfold Cut.credit Cut.high at E
      repeat' first | omega | split at E
    by_cases l : i=t
    · subst i;omega
    exact g G.1 i (by omega)

#print axioms tabulate
end RegisterLimit.Binary
