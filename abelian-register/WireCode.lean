import WireUpper
namespace RegisterLimit.Binary
open UniqueSum UniqueSum.Group
open RegisterLower (Code msg Inputs)
open Counting (count)
open Weighted
attribute [local instance] small laneGroup dualGroup
variable {B N D t k J i j : Nat} {e : Code (Dual J)} {x : Inputs}

open Slope.Grid
variable {j i r L d C : Nat} {z : Mask} {F : V (Dual J)} {f : Nat → Dual J}

/-- Price increase for a row whose bit j is ignored. -/
def extraPrice (j : Nat) := if j<2 then 0 else if j=2 then 2 else if j<6 then 3 else 33

def starts : Nat → Nat → List Nat
  | 2,4 => [0,49,98,147,200,249]
  | 2,5 => [0,40,80,120,160,200,240]
  | 3,4 => [0,48,96,144,192,240]
  | 3,5 => [0,37,80,117,160,197,240]
  | 4,4 => [0,38,76,128,166,204]
  | 4,5 => [0,32,64,96,128,160,192]
  | 5,4 => [0,22,64,86,128,150]
  | 5,5 => [0,13,26,64,77,90,128]
  | 6,2 => [0,38,128,166]
  | 6,3 => [0,29,58,128,157]
  | 6,4 => [0,20,40,60,128,148]
  | 6,5 => [0,11,22,33,44,55,128]
  | 6,6 => [0,2,4,6,8,10,12,14]
  | _,_ => []

def lowPoint (j i x : Nat) := (starts j i)[x]?.getD 0

def SpreadTest (j i r : Nat) :=
  (∀ x : Fin (ranks 4 i+1), edge (lowPoint j i x) j) ∧
  (∀ x y : Fin (ranks 4 i+1), y.val<x.val → lowPoint j i y+r≤lowPoint j i x+2^j)

instance (j i r : Nat) : Decidable (SpreadTest j i r) := by unfold SpreadTest;infer_instance

def testPrice (j i : Nat) : Prop :=
  let r := 87+extraPrice j-9*i
  ranks 4 i*r≤255 ∨ SpreadTest j i r

instance (j i : Nat) : Decidable (testPrice j i) := by unfold testPrice;infer_instance

set_option maxHeartbeats 2000000 in
theorem priceTests (j i : Nat) (l : j<8) : testPrice j i := by
  by_cases d : i<14
  · exact (show ∀ j : Fin 8, ∀ i : Fin 14, testPrice j i by decide) ⟨j,l⟩ ⟨i,d⟩
  have : extraPrice j≤33 := by unfold extraPrice;split <;> first | omega | (split <;> first | omega | (split <;> omega))
  left;rw [show 87+extraPrice j-9*i=0 by omega,Nat.mul_zero];omega

#print axioms priceTests
end RegisterLimit.Binary
