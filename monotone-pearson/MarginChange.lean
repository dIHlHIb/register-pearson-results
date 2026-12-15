import WindowTV
namespace PatternBound
open Coherent CorrelationKernel MarginRaw BlockError Carrier PieceSigns
variable {V F L a b c d p q G : Int} {W n i j k : Nat} {x y : Seq}


/-- The losing side may have nonpositive covariance at any nonnegative threshold. -/
def Margin (G p q V a : Int) (hit : Bool) :=
  if hit then 0<a ∧ 36*(G*p+q)*(G*p+q)*V≤G*q*(6*a)*(G*q*(6*a))
  else a≤0 ∨ q≤G*p ∧ G*q*(6*a)*(G*q*(6*a))≤36*(G*p-q)*(G*p-q)*V

theorem fromGap (gp : 0<G) (pp : 0≤p) (qp : 0<q) (vp : 0<V)
    (g : MarginGap.Gap G p q V (6*a) ∨ a≤0) :
    Margin G p q V a (MarginGap.test p q V (6*a)) := by
  unfold Margin
  rcases g with (⟨h,u⟩|⟨h,u⟩)|g
  · have t := MarginGap.sureHit gp qp vp pp h u _ (by simp; omega : G*(6*a-6*a)*(G*(6*a-6*a))<36*V)
    rw [t,if_pos rfl]
    exact ⟨by omega,u⟩
  · have t := MarginGap.sureMiss gp qp vp h u _ (by simp; omega : G*(6*a-6*a)*(G*(6*a-6*a))<36*V)
    rw [t,if_neg (by decide)]
    omega
  simp [MarginGap.test,show ¬0<6*a by omega,g]

private theorem adjust {U : Int} (gp : 0<G) (qp : 0<q) (pq : p≤q)
    (up : 0<U) (small : G*(U-V)≤V) (side : q≤G*p) :
    36*(G*p-q)*(G*p-q)*U≤36*(G*p)*(G*p)*V := by
  have step : (G-1)*U≤G*V := by
    rw [Int.sub_mul,Int.one_mul]
    rw [Int.mul_sub] at small
    by_cases a : U≤V
    · have := Int.mul_le_mul_of_nonneg_left a (Int.le_of_lt gp)
      omega
    omega
  have x : 0≤G*p-q := by omega
  have y : 0≤G*p := by omega
  have e : G*(G*p-q)≤G*p*(G-1) := by
    rw [Int.mul_sub,Int.mul_sub,Int.mul_one,Int.mul_comm (G*p)]
    have := Int.mul_le_mul_of_nonneg_left pq (Int.le_of_lt gp)
    omega
  have le : (G*p-q)*U≤G*p*V := by
    apply Int.le_of_mul_le_mul_left _ gp
    calc
      _ = G*(G*p-q)*U := by ac_rfl
      _ ≤ G*p*(G-1)*U := Int.mul_le_mul_of_nonneg_right e (Int.le_of_lt up)
      _ = G*p*((G-1)*U) := by ac_rfl
      _ ≤ G*p*(G*V) := Int.mul_le_mul_of_nonneg_left step y
      _ = _ := by ac_rfl
  rw [Int.mul_assoc (36*_ ) _ U,Int.mul_assoc (36*_) _ V]
  exact Int.mul_le_mul (Int.mul_le_mul_of_nonneg_left (by omega) (by decide : (0:Int)≤36))
    le (Int.mul_nonneg x (by omega)) (Int.mul_nonneg (by decide) y)

theorem change {U : Int} (gp : 0<G) (pp : 0≤p) (qp : 0<q) (pq : p≤q)
    (vp : 0<V) (up : 0<U) (hit : Margin G p q V a true) (miss : Margin G p q U b false) :
    V≤G*(U-V) ∨ V≤G*G*((b-a)*(b-a)) := by
  simp only [Margin,if_pos,if_neg,Bool.false_eq_true] at hit miss
  by_cases big : V≤G*(U-V)
  · exact .inl big
  right
  apply Int.le_of_not_gt
  intro e
  have low : 6*b≤0 ∨ G*q*(6*b)*(G*q*(6*b))≤36*(G*p)*(G*p)*V := by
    rcases miss with u|⟨u,t⟩
    · exact .inl (by omega)
    exact .inr (Int.le_trans t (adjust gp qp pq up (by omega) u))
  have err : G*(6*b-6*a)*(G*(6*b-6*a))<36*V := by
    rw [←Int.mul_sub]
    have t := Int.mul_lt_mul_of_pos_left e (by decide : (0:Int)<36)
    rw [show G*(6*(b-a))*(G*(6*(b-a)))=36*(G*G*((b-a)*(b-a))) by
      change _=6*6*(G*G*((b-a)*(b-a))); ac_rfl]
    exact t
  have h := MarginGap.increase gp qp vp (Int.mul_nonneg (by omega) pp) low err (by omega)
  exact Int.not_le.mpr h hit.2


theorem charge {a' b' : Bool} {U Y t : Int} (gp : 0<G) (pp : 0≤p) (qp : 0<q) (pq : p≤q)
    (lp : 0<L) (yp : 0<Y) (vp : L≤V) (up : L≤U)
    (hit : Margin G p q (V*Y) a a') (miss : Margin G p q (U*Y) b b')
    (le : -t≤V-U ∧ V-U≤t) :
    L*Y*(jump a' b':Int)≤G*Y*t+G*G*((b-a)*(b-a)) := by
  have l := Int.mul_le_mul_of_nonneg_right vp (Int.le_of_lt yp)
  have r := Int.mul_le_mul_of_nonneg_right up (Int.le_of_lt yp)
  have m := Int.mul_pos lp yp
  have v := Int.mul_pos gp yp
  have keep := Int.mul_nonneg (Int.le_of_lt v) (show 0≤t by omega)
  have rem := Int.mul_nonneg (RampEnergy.sqn G) (RampEnergy.sqn (b-a))
  by_cases z : a'=b'
  · rw [jump,if_pos z,Int.natCast_zero,Int.mul_zero]; omega
  rw [jump,if_neg z,Int.natCast_one,Int.mul_one]
  have lo := Int.mul_le_mul_of_nonneg_left (show U-V≤t by omega) (Int.le_of_lt v)
  have hi := Int.mul_le_mul_of_nonneg_left le.2 (Int.le_of_lt v)
  have each (u v : Int) : G*Y*(u-v)=G*(u*Y-v*Y) := by
    rw [←Int.sub_mul]; ac_rfl
  rw [each] at lo hi
  cases a' <;> cases b' <;> try contradiction
  · have t := change gp pp qp pq (by omega) (by omega) miss hit
    rw [show (a-b)*(a-b)=(b-a)*(b-a) by rw [show a-b=-(b-a) by omega, Int.neg_mul_neg]] at t
    omega
  have t := change gp pp qp pq (by omega) (by omega) hit miss
  omega

theorem charges (n : Nat) (a t : Seq) (h : Nat → Bool) (Y : Int)
    (pay : ∀ i, i<n → L*Y*(jump (h i) (h (i+1)):Int)≤G*Y*t i+G*G*sq (forward a) i) :
    L*Y*(switches n h:Int)≤G*Y*total n t+G*G*total n (sq (forward a)) := by
  induction n with
  | zero => simp [total,switches]
  | succ n ih =>
    have := ih (fun i p => pay i (by omega))
    have := pay n (by omega)
    rw [switches,Int.natCast_add,total,total]
    simp only [Int.mul_add]; omega

#print axioms charge

end PatternBound
