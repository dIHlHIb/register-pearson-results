import WireExact
import StableTheorem
namespace RegisterLimit.Binary
open UniqueSum UniqueSum.Group
open RegisterLower (Code msg Inputs)
open Counting (count)
open Weighted
attribute [local instance] small laneGroup dualGroup
variable {B N D t k J i j : Nat} {e : Code (Dual J)} {x : Inputs}

open Slope.Grid Readout
variable {p Q : Nat} {r a : Int} {w : Nat → Mask} {dec : Dual J → Nat} {q : Nat → Int}

def Division52 (q : Nat → Int) :=
  ∃ c : Nat, c≤4 ∧ ∀ x : Nat, x≤255 → q x=((x:Int)+c)/52

theorem forceGain (h : Quantizes p q) (e : q 100=q 103) : 624≤p := by
  obtain ⟨u,v,m,c⟩ := h
  have z := c 255 203 (by decide) (by decide)
  have y : q 203≤3 := by
    have a := m 203 255 (by decide) (by decide)
    apply Int.le_of_not_gt;intro no
    have k : q 255=q 203 := by omega
    rw [k,Int.sub_self,Int.mul_zero] at z
    omega
  have bound (x j : Nat) (l : x=j+103) (k : x≤255) (s : q x-q j≤1) : 624≤p := by
    have := c x j k (by omega)
    have b := Int.mul_le_mul_of_nonneg_left s (show (0:Int)≤p by omega)
    rw [Int.mul_one] at b
    omega
  by_cases b : q 100≤1
  · exact bound 103 0 rfl (by decide) (by omega)
  exact bound 203 100 rfl (by decide) (by omega)

theorem division (h : Quantizes 624 q) : Division52 q := by
  obtain ⟨u,v,_,b⟩ := h
  let P (n : Nat) := ∃ x : Nat, x≤255 ∧ (n:Int)=(x:Int)-52*q x+4
  obtain ⟨n,⟨i,k,w⟩,mn⟩ := RegisterLower.least P 4 ⟨0,by decide,by omega⟩
  have := mn 4 ⟨0,by decide,by omega⟩
  refine ⟨4-n,by omega,?_⟩
  intro j l
  have a := b j i l k
  have z := b 255 j (by decide) l
  have t : 0≤(j:Int)-52*q j+4 := by omega
  have := mn ((j:Int)-52*q j+4).toNat ⟨j,l,by omega⟩
  omega


#print axioms division
end RegisterLimit.Binary
