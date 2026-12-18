import WireCode
namespace RegisterLimit.Binary
open UniqueSum UniqueSum.Group
open RegisterLower (Code msg Inputs)
open Counting (count)
open Weighted
attribute [local instance] small laneGroup dualGroup
variable {B N D t k J i j : Nat} {e : Code (Dual J)} {x : Inputs}

open Slope.Grid
variable {j i r L d C : Nat} {z : Mask} {F : V (Dual J)} {f : Nat → Dual J}

theorem maskedApprox (p : Paid (main J) (side J) 4 L d F)
    (fit : LocalBits z f) (off : z j=false) (gap : SpreadTest j i r) :
    ∃ A, Lives f 255 r F A ∧ Paid (main J) (side J) 4 L (d+(i+1)) (plusV F A) := by
  let low := lowPoint j i
  obtain ⟨A,m,e⟩ := approximate (axesWide J) (sideTwice J) (j:=i+1) (N:=ranks 4 i)
    (r:=1) p (fun x => f (low x)) (by rw [Nat.mul_one];exact Nat.le_refl _)
  refine ⟨A,?_,e⟩
  intro a t
  obtain ⟨x,y,u,v,w⟩ := m a t
  have R : edge (low x) j := gap.1 ⟨x,by omega⟩
  have W : low y+r≤low x+2^j := gap.2 ⟨x,by omega⟩ ⟨y,by omega⟩ v
  have eq := fit (low x) (low x+2^j) (Nat.le_trans (Nat.le_add_right _ _) R.1) R.1
    (fun k l q => R.2 ⟨k,l⟩ (by intro h;change k=j at h;rw [h,off] at q;contradiction))
  exact ⟨_,_,R.1,W,by rw [←eq];exact w⟩

theorem chargeRow (fit : LocalBits z f) (off : z j=false) (l : j<8) :
    Ticket J 4 9 [asRow f] (87+(extraPrice j:Int)) := by
  apply Ticket.ofApprox
  intro L d F p i
  have e : ∃ A, Lives f 255 (87+extraPrice j-9*i) F A ∧
      Paid (main J) (side J) 4 L (d+(i+1)) (plusV F A) := by
    rcases priceTests j i l with h|h
    · exact approximate (axesWide J) (sideTwice J) p f h
    exact maskedApprox p fit off h
  obtain ⟨A,m,a⟩ := e
  have same : Reach [] 0 A A := by
    intro z t
    refine ⟨_,_,_,_,_,_,.nil,.nil,by decide,?_⟩
    rwa [Slope.delta,entryZero,opposite,RegisterLower.rightZero]
  have g : book J (asRow f)=f := by funext i;exact restore (f i)
  rw [←g] at m
  exact ⟨A,same.push m (by omega),a⟩

def omission (z : Mask) : Nat :=
  if z 7=false ∨ z 6=false then 33 else
  if z 5=false ∨ z 4=false ∨ z 3=false then 3 else
  if z 2=false then 2 else 0

theorem charge (fit : LocalBits z f) : Ticket J 4 9 [asRow f] (87+(omission z:Int)) := by
  have P (j : Nat) (m : z j=false) (l : j<8) (u : Nat) (w : extraPrice j=u) :
      Ticket J 4 9 [asRow f] (87+(u:Int)) := by
    rw [←w];exact chargeRow fit m l
  unfold omission
  split
  · rename_i h
    rcases h with v|v <;> apply P _ v (by decide) _ (by decide)
  split
  · rename_i h
    rcases h with v|v|v <;> apply P _ v (by decide) _ (by decide)
  split
  · rename_i v
    apply P _ v (by decide) _ (by decide)
  have g := baseTicket (J:=J) (C:=87) [asRow f] (w:=4) (P:=9) (fun i => (fourPrices i).2.1)
  rw [show ((87:Nat):Int)*([asRow f].length:Int)=87+(0:Nat) by simp] at g
  exact g

#print axioms charge
end RegisterLimit.Binary
