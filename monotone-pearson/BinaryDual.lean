import BinaryRetain
namespace BinaryPearson
open Coherent CorrelationKernel MarginRaw BlockError Carrier PieceSigns PatternBound PatternBound.Bounded
variable {r s W g J a m q i j n k P L d T b : Nat} {U A B : Int} {x y : Seq}

variable {z : Seq} {C D : Int}

/-- On each retained jump the sum of the two adjacent samples is one. -/
def middle (W : Nat) (C : Int) (x : Seq) : Seq :=
  fun j => (W:Int)*(x j+x (j+1))-C
def combineDual (W : Nat) (C A B : Int) (x z : Seq) : Seq :=
  fun i => B*z i + A*middle W C x i

theorem pairCost (W : Nat) (C A B : Int) (x z : Seq) (j : Nat)
    (u : x j=0 ∨ x j=1) (v : x (j+1)=0 ∨ x (j+1)=1)
    (p : z j=0 ∨ z j=jumpAt x j) :
    sq (combineDual W C A B x z) j =
    B*B*sq z j + (2*A*B*((W:Int)-C))*z j + A*A*sq (middle W C x) j := by
  have w : z j*middle W C x j=((W:Int)-C)*z j := by
    rcases p with p|p
    · simp [p]
    rw [p,jumpAt,middle]
    rcases u with u|u <;> rcases v with v|v <;>
      simp [u,v,Int.mul_comm]
  let t := middle W C x j
  change (B*z j+A*t)*(B*z j+A*t)=B*B*(z j*z j)+_+A*A*(t*t)
  rw [Int.add_mul,Int.mul_add,Int.mul_add,
    show B*z j*(B*z j)=B*B*(z j*z j) by ac_rfl,
    show A*t*(A*t)=A*A*(t*t) by ac_rfl,
    show B*z j*(A*t)=A*B*(z j*t) by ac_rfl,
    show A*t*(B*z j)=A*B*(z j*t) by ac_rfl,
    show z j*t=((W:Int)-C)*z j from w,
    show 2*A*B*((W:Int)-C)*z j=2*(A*B*(((W:Int)-C)*z j)) by ac_rfl]
  omega

/-- Weighted contrast plus common component, with an exact endpoint term.
The unit of B includes the factor W in the scaled mean. -/
theorem dual (bin : bits W x) (p : Pick x y W D)
    (C A B : Int) (pos : 0≤B)
    (live : 0≤B*value W (jumpAt x) y+A*value W (middle W C x) y) :
    ∃ l : Int, 0≤l ∧ l≤D ∧ l≤total W (sq (jumpAt x)) ∧
      let v := B*value W (jumpAt x) y+A*value W (middle W C x) y
      v*v ≤ (B*B*l + (2*A*B*((W:Int)-C))*(x W-x 0) +
        A*A*total W (sq (middle W C x)))*total W (sq y) := by
  obtain ⟨z,kept,t,e,better⟩ := p
  refine ⟨total W (sq z),energyPos _ _,e,?_,?_⟩
  · apply mono
    intro j hj
    unfold sq
    rcases kept _ hj with u|u
    · rw [u,Int.zero_mul]; exact RampEnergy.sqn _
    rw [u]; exact Int.le_refl _
  intro v
  let a := combineDual W C A B x z
  have w : total W (sq a) = B*B*total W (sq z)+(2*A*B*((W:Int)-C))*(x W-x 0)+
      A*A*total W (sq (middle W C x)) := by
    rw [←t,←left,←left W z,←left W (sq (middle W C x)),←Carrier.add,←Carrier.add]
    apply congrSum
    intro i hi
    exact pairCost W C A B x z i (bin i (by omega)) (bin (i+1) (by omega)) (kept i hi)
  have l : v≤total W (fun j => a j*y j) := by
    simp only [a,combineDual,Int.add_mul,Int.mul_assoc B,Int.mul_assoc A,Carrier.add,left]
    exact Int.add_le_add_right (Int.mul_le_mul_of_nonneg_left better pos) _
  rw [←w]
  exact Int.le_trans (Int.mul_self_le_mul_self live l) (dotCost a y W)

#print axioms pairCost
#print axioms dual
def sumPair (W : Nat) (x : Seq) := total W x+total W (shift x 1)

theorem parallelogram (u v : Int) :
    (u+v)*(u+v) = 2*(u*u+v*v)-(v-u)*(v-u) := by
  simp only [Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,Int.mul_comm v u]; omega

theorem centerPair (W : Nat) (x : Seq) :
    total W (sq (middle W (sumPair W x) x))=
      2*((W:Int)*(cov W x x+cov W (shift x 1) (shift x 1)))-
      (W:Int)*W*total W (sq (jumpAt x))+(W:Int)*((x W-x 0)*(x W-x 0)) := by
  let f := fun i => x i+x (i+1)
  have a : total W f=sumPair W x := by
    unfold f sumPair; rw [Carrier.add]
    congr 1; apply congrSum; intro i _; simp [shift,Nat.add_comm]
  have b : total W (sq f)=
      2*(total W (sq x)+total W (sq (shift x 1)))-total W (sq (jumpAt x)) := by
    rw [←Carrier.add,←left,←Carrier.sub]
    apply congrSum
    intro j _
    simp only [sq,shift,f,jumpAt,Nat.add_comm 1 j]
    exact parallelogram _ _
  have c : total W (sq (middle W (sumPair W x) x))=(W:Int)*cov W f f := by
    rw [←centeredMass]
    apply congrSum; intro j hj
    rw [sq,sq,center,if_pos hj,a]; rfl
  have e := slide W 0 x
  rw [show shift x 0=x by funext j; simp [shift],Nat.zero_add,Nat.zero_add] at e
  have u := parallelogram (total W x) (total W (shift x 1))
  rw [show total W (shift x 1)-total W x=x W-x 0 by omega] at u
  change sumPair W x*sumPair W x=_ at u
  rw [c,show cov W f f=(W:Int)*total W (sq f)-total W f*total W f by rfl,b,a,u]
  change _ = 2*((W:Int)*(((W:Int)*total W (sq x)-total W x*total W x)+
    ((W:Int)*total W (sq (shift x 1))-total W (shift x 1)*total W (shift x 1))))- _ + _
  simp only [Int.mul_sub,Int.mul_add,Int.mul_left_comm (W:Int) 2,Int.mul_assoc]
  omega

#print axioms centerPair
end BinaryPearson
