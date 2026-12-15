import YoungSum
namespace PatternBound
open Coherent CorrelationKernel MarginRaw BlockError Carrier PieceSigns
variable {V F L a b c d p q G : Int} {W n i j k : Nat} {x y : Seq}


def center (W : Nat) (y : Seq) : Seq :=
  fun j => if j<W then (W:Int)*y j-total W y else 0

def lag (f : Seq) : Seq := fun j => if j=0 then 0 else f (j-1)
def kernel (W : Nat) (y : Seq) := fun j => lag (center W y) j-center W y j
def tv (W : Nat) (y : Seq) := total (W+1) (fun j => mag (kernel W y j))
def prodAt (W : Nat) (x y : Seq) : Seq := fun i => cov W (shift x i) y

theorem dot (W i : Nat) (x y : Seq) :
    total W (fun j => center W y j*x (i+j))=prodAt W x y i := by
  unfold prodAt cov
  rw [←left W _ (W:Int),←factor W _ (total W y),←Carrier.sub]
  apply congrSum
  intro j h
  rw [center,if_pos h,Int.sub_mul,shift]
  congr 1 <;> ac_rfl

theorem difference (W i : Nat) (x y : Seq) :
    total (W+1) (fun j => kernel W y j*x (i+j))=
      prodAt W x y (i+1)-prodAt W x y i := by
  have first : total (W+1) (fun j => lag (center W y) j*x (i+j))=prodAt W x y (i+1) := by
    rw [Nat.add_comm W 1,splitSum,←dot]
    have eq : total 1 (fun j => lag (center W y) j*x (i+j))=0 := by simp [total,lag]
    rw [eq,Int.zero_add]
    apply congrSum
    intro j _
    simp only [lag,if_neg (show 1+j≠0 by omega),show 1+j-1=j by omega,Nat.add_assoc]
  have last : total (W+1) (fun j => center W y j*x (i+j))=prodAt W x y i := by
    rw [total,dot]
    simp [center]
  simp only [kernel,Int.sub_mul,Carrier.sub,first,last]

theorem dotVariation (W n : Nat) (x y : Seq) :
    total n (sq (forward (prodAt W x y)))≤tv W y*tv W y*total (n+W) (sq x) := by
  have h := young n W x (kernel W y)
  simp only [difference] at h
  exact h

theorem centeredMass (W : Nat) (y : Seq) :
    total W (sq (center W y))=(W:Int)*cov W y y := by
  have h : total W (sq (center W y))=
      total W (fun j => (W:Int)*((W:Int)*(y j*y j))-
        2*((W:Int)*(y j*total W y))+total W y*total W y) := by
    apply congrSum
    intro j hi
    rw [sq,center,if_pos hi,Int.sub_mul,Int.mul_sub,Int.mul_sub]
    rw [show (W:Int)*y j*((W:Int)*y j)=(W:Int)*((W:Int)*(y j*y j)) by ac_rfl,
      show (W:Int)*y j*total W y=(W:Int)*(y j*total W y) by ac_rfl,
      show total W y*((W:Int)*y j)=(W:Int)*(y j*total W y) by ac_rfl]
    omega
  rw [h,Carrier.add,Carrier.sub,left,left,left,left,factor,Carrier.flat,cov,Int.mul_sub]
  omega

#print axioms dotVariation
#print axioms centeredMass

end PatternBound
