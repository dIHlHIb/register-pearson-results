import TemplateBound
namespace PatternBound
open Coherent CorrelationKernel MarginRaw BlockError Carrier PieceSigns
variable {V F L a b c d p q G : Int} {W n i j k : Nat} {x y : Seq}


def affine (a b : Int) (x : Seq) : Seq := fun i => a*x i-b

theorem covL (W : Nat) (a b : Int) (x y : Seq) :
    cov W (affine a b x) y=a*cov W x y := by
  have part : (fun i => affine a b x i*y i)=
      (fun i => a*(x i*y i)-b*y i) := by
    funext i
    rw [affine,Int.sub_mul,Int.mul_assoc]
  rw [cov,cov,part,Carrier.sub,left,left]
  unfold affine
  rw [Carrier.sub,left,Carrier.flat]
  simp only [Int.mul_sub,Int.sub_mul,Int.mul_assoc,Int.mul_left_comm (W:Int) a]
  omega

theorem symmetric (W : Nat) (x y : Seq) : cov W x y=cov W y x := by
  rw [cov,cov,Int.mul_comm (total W x),show (fun i => x i*y i)=(fun i => y i*x i)
    from funext (fun i => Int.mul_comm _ _)]

theorem covBoth (W : Nat) (a b : Int) (x : Seq) :
    cov W (affine a b x) (affine a b x)=a*a*cov W x x := by
  rw [covL,symmetric,covL,Int.mul_assoc]

theorem meanMass (W : Nat) (x : Seq) :
    total W (sq (affine W (total W x) x))=(W:Int)*cov W x x := by
  rw [←centeredMass]
  apply congrSum
  intro i h
  simp only [sq,affine,center,if_pos h]

theorem dif (x y : Int) : (x-y)*(x-y)≤2*(x*x+y*y) := by
  have h := RampEnergy.sqn (x+y)
  simp only [Int.sub_mul,Int.mul_sub,Int.add_mul,Int.mul_add,Int.mul_comm y x] at h ⊢
  omega

theorem moveMean (n : Nat) (W a b : Int) (x : Seq) :
    total n (sq (affine W a x))≤
      2*(total n (sq (affine W b x))+(n:Int)*((a-b)*(a-b))) := by
  have p := mono n (sq (affine W a x))
    (fun i => 2*(sq (affine W b x) i+(a-b)*(a-b))) (by
      intro i _
      have t := dif (W*x i-b) (a-b)
      rw [show W*x i-b-(a-b)=W*x i-a by omega] at t
      exact t)
  rw [left,Carrier.add,Carrier.flat] at p
  exact p

theorem twoMeans (n : Nat) (W a b : Int) (x : Seq) :
    (n:Int)*((a-b)*(a-b))≤2*(total n (sq (affine W a x))+total n (sq (affine W b x))) := by
  have p := mono n (fun _ => (a-b)*(a-b))
    (fun i => 2*(sq (affine W a x) i+sq (affine W b x) i)) (by
      intro i _
      have t := dif (W*x i-a) (W*x i-b)
      rw [show W*x i-a-(W*x i-b)=-(a-b) by omega,Int.neg_mul_neg] at t
      exact t)
  rw [Carrier.flat,left,Carrier.add] at p
  exact p

theorem translate (x : Seq) (i j : Nat) :
    shift (shift x i) j=shift x (i+j) := by
  funext k
  simp [shift,Nat.add_assoc]

theorem centerBudget (x : Seq) (short : n+n≤W)
    (lo : varAt W x 0≤4*L) (hi : varAt W x n≤4*L) :
    total (n+W) (sq (affine W (total W x) x))≤80*((W:Int)*L) := by
  let a := total W x
  let b := total W (shift x n)
  let z := affine W a x
  let r := shift x n
  have q := meanMass W x
  have t := meanMass W (shift x n)
  have u := twoMeans (W-n) W a b r
  have m := portion (W:=W) (i:=n) (n:=W-n) z (by omega)
  have w := portion (W:=W) (i:=0) (n:=W-n) (affine W b r) (by omega)
  have zero (x : Seq) : shift x 0=x := by funext j; simp [shift]
  rw [zero] at w
  change total (W-n) (sq (affine W a r))≤total W (sq z) at m
  change total W (sq z)=(W:Int)*cov W x x at q
  change total W (sq (affine W b r))=(W:Int)*cov W r r at t
  have d := Int.mul_le_mul_of_nonneg_right
    (show (W:Int)≤((W-n:Nat):Int)+((W-n:Nat):Int) by omega) (RampEnergy.sqn (a-b))
  rw [Int.add_mul] at d
  have first := portion (W:=W) (i:=0) (n:=n) z (by omega)
  rw [zero] at first
  have last := moveMean W W a b r
  have v := splitSum n W (sq z)
  change total (n+W) (sq z)=total n (sq z)+total W (sq (affine W a r)) at v
  change total (n+W) (sq z)≤_
  unfold varAt at lo hi
  rw [zero] at lo
  have l := Int.mul_le_mul_of_nonneg_left lo (show 0≤(W:Int) by omega)
  have h := Int.mul_le_mul_of_nonneg_left hi (show 0≤(W:Int) by omega)
  rw [Int.mul_left_comm (W:Int) 4] at l h
  change (W:Int)*cov W r r≤4*((W:Int)*L) at h
  have := energyPos W z
  omega

#print axioms centerBudget

end PatternBound
