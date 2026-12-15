import SharpMiddle
namespace TripleSearch.Lag
open BlockError Coherent CorrelationKernel MarginRaw PatternBound Trace

theorem tailGap (n h u v : Int) (hp : 1≤h) (large : 2*h≤n)
    (a : 0≤v) (b : v≤u) (c : u≤h) :
    (n-h)*((u-v)*(u-v)) ≤ h*(2*h*(n-h)-(u*(n-u)+v*(n-v))) := by
  let d := u-v
  have w := Int.mul_nonneg (show 0≤h-u by omega) (show 0≤n-h-u by omega)
  have t := Int.mul_nonneg (show 0≤h-u by omega) (show 0≤n-h+u-2*v by omega)
  have g : d*(n-2*h)+d*d≤2*h*(n-h)-(u*(n-u)+v*(n-v)) := by
    unfold d
    simp only [Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,Int.mul_assoc,Int.mul_comm h n,
      Int.mul_comm u n,Int.mul_comm v n,Int.mul_comm u h,Int.mul_comm v h,Int.mul_comm v u,
      Int.mul_left_comm h 2,Int.mul_left_comm u 2,Int.mul_left_comm v 2] at w t ⊢
    omega
  have p := Int.mul_le_mul_of_nonneg_left g (show 0≤h by omega)
  have f := Int.mul_nonneg (show 0≤n-2*h by omega)
    (Int.mul_nonneg (show 0≤d by unfold d;omega) (show 0≤h-d by unfold d;omega))
  have z : (n-h)*(d*d)+(n-2*h)*(d*(h-d))=h*(d*(n-2*h)+d*d) := by
    rw [Int.mul_sub d h d,Int.mul_sub (n-2*h),Int.mul_add,
        show (n-2*h)*(d*h)=h*(d*(n-2*h)) by ac_rfl,
        Int.sub_mul n h,Int.sub_mul n (2*h),Int.mul_assoc 2]
    omega
  change (n-h)*(d*d)≤_
  omega

theorem tailEst (n h y d : Int) (hp : 1≤h) (large : 2*h≤n)
    (p : 0≤y) (gap : (n-h)*(d*d)≤h*(2*h*(n-h)-y)) :
    (n*n-1)*(d*d)+3*(y*y) ≤ 12*(h*h)*((n-h)*(n-h)) := by
  let m := 2*h*(n-h)
  have a : 0≤n-h := by omega
  have b := Int.mul_nonneg a (RampEnergy.sqn d)
  have s : 0≤m-y := by
    apply Int.le_of_mul_le_mul_left _ (show 0<h by omega)
    rw [Int.mul_zero];exact Int.le_trans b gap
  have u := Int.mul_nonneg p s
  have t := Int.mul_le_mul_of_nonneg_left gap a
  rw [←Int.mul_assoc,show (n-h)*(h*(2*h*(n-h)-y))=h*(n-h)*(m-y) by unfold m;ac_rfl] at t
  have r := squareMono (show 0≤n by omega) (show n≤2*(n-h) by omega)
  rw [show 2*(n-h)*(2*(n-h))=4*((n-h)*(n-h)) by rw [show (4:Int)=2*2 by decide];ac_rfl] at r
  have h2 := RampEnergy.sqn (n-h)
  have v := Int.mul_le_mul_of_nonneg_right (show n*n-1≤6*((n-h)*(n-h)) by omega) (RampEnergy.sqn d)
  rw [Int.mul_assoc 6] at v
  have e : 2*(h*(n-h)*(m-y))=m*m-m*y := by
    rw [←Int.mul_sub,←Int.mul_assoc]
    unfold m;ac_rfl
  rw [show 12*(h*h)*((n-h)*(n-h))=3*(m*m) by unfold m;rw [show (12:Int)=3*2*2 by decide];ac_rfl]
  rw [Int.mul_sub,Int.mul_comm y m] at u
  omega

#print axioms tailGap
#print axioms tailEst
end TripleSearch.Lag
