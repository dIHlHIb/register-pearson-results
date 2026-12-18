import SixBill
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

theorem bitCharge (h : ∀ i, i<t → Few (asRow (e i)) (n i))
    (a : ∀ i, LocalBits (w i) (e i)) (hi : ∀ i, i<t → w i 6=true ∧ w i 7=true)
    (l : ∀ i, i<t → 5≤n i) :
    ∃ x, Delta (asList e t) x 0 false ∧ 101*(t:Int)≤x+10*count t n ∧
      (22*t≤reads w t+3*count t n+shortfall w n t ∨ 101*(t:Int)+22≤x+10*count t n) := by
  unfold reads shortfall
  induction t with
  | zero => exact ⟨0,.nil,by simp [count],Or.inl (by simp)⟩
  | succ t ih =>
    obtain ⟨x,r,u,v⟩ := ih (fun i m => h i (by omega)) (fun i m => hi i (by omega))
      (fun i m => l i (by omega))
    obtain ⟨Y,Z⟩ := hi t (by omega)
    have A := h t (by omega)
    have U := l t (by omega)
    have B : 2≤costBits (w t) := by simp only [costBits,count,Y,Z,Bool.toNat_true];omega
    simp only [count,asList]
    by_cases p : n t=6 ∧ costBits (w t)≤3
    · rw [p.1] at A
      obtain ⟨_,X,K⟩ := threeReads A (a t) Y Z p.2
      exact ⟨_,X.add r,by omega,Or.inr (by omega)⟩
    obtain ⟨y,X,K⟩ := A.free (x:=101-10*(n t:Int)) (by omega)
    exact ⟨_,X.add r,by omega,by split <;> omega⟩

theorem shortCount (h : ∀ i, i<t → Few (asRow (e i)) (n i))
    (a : ∀ i, LocalBits (w i) (e i)) (hi : ∀ i, i<t → w i 6=true ∧ w i 7=true)
    (l : ∀ i, i<t → 5≤n i) (cap : count t n≤5*t+2)
    {M : Int} (s : Sharp M (asList e t)) : 7*t≤reads w t+shortfall w n t+6 := by
  obtain ⟨x,r,u,v⟩ := bitCharge h a hi l
  have := s r (by simp)
  rw [asLen] at this
  omega

#print axioms shortCount
end RegisterLimit.Binary
