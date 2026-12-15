import EdgePeriod

/-! Convexity of the signed, squared Pearson threshold on a cell of
    affine moments. Integer barycentric weights suffice. -/
namespace StepSweep
variable {a b x y z f g h c u v q r : Int}

private theorem squares (a b u v : Int) :
    (a+b)*(a*(u*u)+b*(v*v))-(a*u+b*v)*(a*u+b*v)=a*b*((u-v)*(u-v)) := by
  simp only [Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub]
  rw [show a*(a*(u*u))=a*u*(a*u) by ac_rfl,
    show a*(b*(v*v))=a*b*(v*v) by ac_rfl,
    show b*(a*(u*u))=a*b*(u*u) by ac_rfl,
    show b*(b*(v*v))=b*v*(b*v) by ac_rfl,
    show a*u*(b*v)=a*b*(u*v) by ac_rfl,
    show b*v*(a*u)=a*b*(v*u) by ac_rfl]
  omega

private theorem sqBound (ha : 0≤a) (hb : 0≤b) (pos : 0<a+b)
    (value : ((a+b)*c)*((a+b)*c)≤(a*u+b*v)*(a*u+b*v)) :
    (a+b)*(c*c)≤a*(u*u)+b*(v*v) := by
  have sq := Int.mul_nonneg (Int.mul_nonneg ha hb) (RampEnergy.sqn (u-v))
  rw [←squares] at sq
  rw [show (a+b)*c*((a+b)*c)=(a+b)*((a+b)*(c*c)) by ac_rfl] at value
  apply Int.le_of_not_gt
  intro bad
  have := Int.mul_lt_mul_of_pos_left bad pos
  omega

private theorem clipped (ha : 0≤a) (hb : 0≤b) (pos : 0<a+b)
    (C : (a+b)*c=a*u+b*v) :
    (a+b)*(max c 0*max c 0)≤a*(max u 0*max u 0)+b*(max v 0*max v 0) := by
  apply sqBound ha hb pos
  have left : 0≤(a+b)*max c 0 := Int.mul_nonneg (Int.le_of_lt pos) (Int.le_max_right _ _)
  have right : (a+b)*max c 0≤a*max u 0+b*max v 0 := by
    by_cases hc : 0≤c
    · rw [Int.max_eq_left hc,C]
      exact Int.add_le_add (Int.mul_le_mul_of_nonneg_left (Int.le_max_left _ _) ha)
        (Int.mul_le_mul_of_nonneg_left (Int.le_max_left _ _) hb)
    rw [Int.max_eq_right (show c≤0 by omega),Int.mul_zero]
    exact Int.add_nonneg (Int.mul_nonneg ha (Int.le_max_right _ _)) (Int.mul_nonneg hb (Int.le_max_right _ _))
  exact Int.mul_le_mul right right left (Int.le_trans left right)

def score (q r c x f : Int) := q*(max c 0*max c 0)+r*(x*x-f)

theorem convexScore (ha : 0≤a) (hb : 0≤b) (pos : 0<a+b)
    (Q : 0≤q) (R : 0≤r)
    (C : (a+b)*c=a*u+b*v) (X : (a+b)*x=a*y+b*z) (F : (a+b)*f=a*g+b*h) :
    (a+b)*score q r c x f≤a*score q r u y g+b*score q r v z h := by
  have l := Int.mul_le_mul_of_nonneg_left (clipped ha hb pos C) Q
  have t := sqBound (c:=x) (u:=y) (v:=z) ha hb pos (by rw [X]; exact Int.le_refl _)
  have j : (a+b)*(x*x-f)≤a*(y*y-g)+b*(z*z-h) := by
    rw [Int.mul_sub,F,Int.mul_sub,Int.mul_sub]; omega
  have k := Int.mul_le_mul_of_nonneg_left j R
  rw [Int.mul_add q (a*_) (b*_)] at l
  rw [Int.mul_add r (a*_) (b*_)] at k
  unfold score
  rw [Int.mul_add,Int.mul_add a,Int.mul_add b,
      Int.mul_left_comm (a+b) q,Int.mul_left_comm (a+b) r,
      Int.mul_left_comm a q,Int.mul_left_comm a r,Int.mul_left_comm b q,Int.mul_left_comm b r]
  omega

theorem positiveScore (q r c s f : Int) (w : 0≤r) (nonneg : s*s≤f) :
    0<score q r c s f ↔ 0<c ∧ r*(f-s*s)<q*(c*c) := by
  unfold score
  rw [show r*(s*s-f)= -(r*(f-s*s)) by rw [←Int.mul_neg]; congr 1; omega]
  by_cases h : 0<c
  · rw [Int.max_eq_left (show 0≤c by omega)]; omega
  rw [Int.max_eq_right (show c≤0 by omega),Int.zero_mul,Int.mul_zero]
  have := Int.mul_nonneg w (show 0≤f-s*s by omega)
  omega

theorem negativeScore (q r c s f : Int) (w : 0<r) (nonneg : s*s≤f)
    (flat : s*s=f → c=0) :
    0≤score q r (-c) s f ↔ c≤0 ∧ r*(f-s*s)≤q*(c*c) := by
  unfold score
  rw [show r*(s*s-f)= -(r*(f-s*s)) by rw [←Int.mul_neg]; congr 1; omega]
  by_cases h : c≤0
  · rw [Int.max_eq_left (show 0≤ -c by omega),Int.neg_mul_neg]; omega
  rw [Int.max_eq_right (show -c≤0 by omega),Int.zero_mul,Int.mul_zero]
  have := Int.mul_pos w (show 0<f-s*s by omega)
  omega

#print axioms positiveScore
#print axioms negativeScore
#print axioms convexScore
end StepSweep
