import TemplateTV
namespace PatternBound
open Coherent CorrelationKernel MarginRaw BlockError Carrier PieceSigns
variable {V F L a b c d p q G : Int} {W n i j k : Nat} {x y : Seq}


def varAt (W : Nat) (x : Seq) : Seq := fun i => cov W (shift x i) (shift x i)
def fee (W : Nat) (F : Int) (x : Seq) : Seq :=
  fun i => 2*((W:Int)*(sq x i+sq x (i+W)))+2*F

theorem slide (W i : Nat) (x : Seq) :
    total W (shift x i)-total W (shift x (i+1))=x i-x (i+W) := by
  have t := splitSum 1 W (shift x i)
  rw [Nat.add_comm 1 W,total] at t
  simp only [total,shift,Nat.add_zero,Int.zero_add,Nat.add_assoc] at t ⊢
  rw [show shift x (i+1)=(fun j => x (i+(1+j))) from funext (fun j => by simp [shift,Nat.add_assoc])]
  omega

theorem meanEdge (W : Nat) (x y : Seq) (u v : Int)
    (a : total W (sq x)≤F) (b : total W (sq y)≤F)
    (h : total W x-total W y=u-v) :
    total W x*total W x-total W y*total W y≤(W:Int)*(u*u+v*v)+2*F := by
  have p := loss W x u
  have q := loss W y u
  have r := loss W x (-v)
  have t := loss W y (-v)
  simp only [Int.neg_mul_neg,Int.neg_mul,Int.mul_neg,Int.neg_neg] at r t
  have eq := congrArg (· * (total W x+total W y)) h
  simp only [Int.sub_mul,Int.mul_add,Int.mul_comm (total W y) (total W x)] at eq
  rw [Int.mul_add]
  omega

theorem varEdge (W : Nat) (x : Seq) (i : Nat) (h : i<n) :
    let F := total (n+W) (sq x)
    let z := varAt W x i-varAt W x (i+1)
    (-fee W F x i)≤z ∧ z≤fee W F x i := by
  intro F z
  have f := slide W i x
  have p := portion (i:=i) (W:=n+W) (n:=W) x (by omega)
  have q := portion (i:=i+1) (W:=n+W) (n:=W) x (by omega)
  have a := meanEdge W _ _ _ _ p q f
  have b := meanEdge W _ _ (x (i+W)) (x i) q p (by omega)
  have g := congrArg ((W:Int)*·) (slide W i (sq x))
  change (W:Int)*(total W (sq (shift x i))-total W (sq (shift x (i+1))))=
    (W:Int)*(x i*x i-x (i+W)*x (i+W)) at g
  have u := Int.mul_nonneg (by omega : 0≤(W:Int)) (RampEnergy.sqn (x i))
  have v := Int.mul_nonneg (by omega : 0≤(W:Int)) (RampEnergy.sqn (x (i+W)))
  simp only [Int.mul_add,Int.mul_sub] at a b g
  change -(2*((W:Int)*(x i*x i+x (i+W)*x (i+W)))+2*F)≤
    (W:Int)*total W (sq (shift x i))-total W (shift x i)*total W (shift x i)-
    ((W:Int)*total W (sq (shift x (i+1)))-total W (shift x (i+1))*total W (shift x (i+1))) ∧
    (W:Int)*total W (sq (shift x i))-total W (shift x i)*total W (shift x i)-
    ((W:Int)*total W (sq (shift x (i+1)))-total W (shift x (i+1))*total W (shift x (i+1)))≤2*((W:Int)*(x i*x i+x (i+W)*x (i+W)))+2*F
  unfold F
  rw [Int.mul_add (W:Int)]
  constructor <;> omega

theorem feeBudget (x : Seq) (h : n≤W) :
    let F := total (n+W) (sq x)
    total n (fee W F x)≤6*((W:Int)*F) := by
  intro F
  have a : total n (sq x)≤F := by
    have t := portion (i:=0) (n:=n) (W:=n+W) x (by omega)
    rw [show shift x 0=x from funext (fun i => by simp [shift])] at t
    exact t
  have b : total n (fun i => sq x (i+W))≤F := by
    rw [show (fun i => sq x (i+W))=sq (shift x W) from funext
      (fun i => by simp [sq,shift,Nat.add_comm])]
    exact portion x (by omega)
  have p := Int.mul_le_mul_of_nonneg_left (Int.add_le_add a b) (by omega : 0≤(W:Int))
  rw [Int.mul_add _ F F] at p
  have u := Int.mul_le_mul_of_nonneg_right (by omega : (n:Int)≤W) (energyPos (n+W) x)
  change (n:Int)*F≤(W:Int)*F at u
  unfold fee
  rw [Carrier.add,left,left,Carrier.add,Carrier.flat,Int.mul_left_comm (n:Int) 2]
  omega

#print axioms varEdge
#print axioms feeBudget

end PatternBound
