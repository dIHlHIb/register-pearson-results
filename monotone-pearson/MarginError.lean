import MarginGap

/-! The fourth difference tolerance used by the partition fits strictly
    inside the scaled covariance margin for any two steep signals. -/
namespace MarginError

private theorem energy {W : Nat} {x : Int} (wp : 2≤W)
    (bound : 9*((W:Int)*BlockError.weight W) ≤ 12*x) :
    0<x ∧ (W:Int)*(W:Int)^3 ≤ 2*x := by
  have w : (2:Int)≤(W:Int) := by omega
  have s : (4:Int)≤(W:Int)*(W:Int) :=
    Int.mul_le_mul w w (by decide) (by omega)
  have z := Int.mul_le_mul_of_nonneg_left s (show 0≤(W:Int)*(W:Int) by omega)
  rw [show (W:Int)*W*(W*W)=(W:Int)*(W:Int)^3 by
    simp only [Int.pow_succ,Int.pow_zero,Int.one_mul]; ac_rfl] at z
  unfold BlockError.weight at bound
  rw [Int.mul_sub] at bound
  omega

theorem bound {W G : Nat} {x y u v m : Int} (wp : 2≤W) (gp : 0<G)
    (hx : 9*((W:Int)*BlockError.weight W) ≤12*x)
    (hy : 9*((W:Int)*BlockError.weight W) ≤12*y)
    (err : 8*G*(u-v).natAbs≤6*W^3) :
    0<x*y ∧ ((G:Int)*(((W:Int)*u-m)-((W:Int)*v-m)))*
      ((G:Int)*(((W:Int)*u-m)-((W:Int)*v-m)))<36*(x*y) := by
  have gw := Nat.mul_pos gp (show 0<W by omega)
  obtain ⟨xp,ex⟩ := energy wp hx
  obtain ⟨yp,ey⟩ := energy wp hy
  let z := (G:Int)*(((W:Int)*u-m)-((W:Int)*v-m))
  have val : z=(G:Int)*((W:Int)*(u-v)) := by
    unfold z
    rw [Int.mul_sub (W:Int) u v]
    congr 1
    omega
  have werr := Nat.mul_le_mul_left W err
  rw [show W*(8*G*(u-v).natAbs)=8*(G*(W*(u-v).natAbs)) by ac_rfl,
    show W*(6*W^3)=6*(W*W^3) by ac_rfl] at werr
  have sz : 8*(z.natAbs:Int)≤6*((W:Int)*(W:Int)^3) := by
    rw [val,Int.natAbs_mul,Int.natAbs_mul]
    change 8*((G*(W*(u-v).natAbs):Nat):Int) ≤ _
    have e := Int.ofNat_le.mpr werr
    simpa only [Int.natCast_mul,Int.natCast_pow] using e
  have ax : (z.natAbs:Int) < 6*x := by omega
  have ay : (z.natAbs:Int) < 6*y := by omega
  refine ⟨Int.mul_pos xp yp,?_⟩
  change z*z<_
  calc
    _ = (z.natAbs:Int)*(z.natAbs:Int) := by
      rcases Int.natAbs_eq z with pos|neg
      · rw [←pos]
      · conv => lhs; rw [neg,Int.neg_mul_neg]
    _ ≤ (6*x)*(z.natAbs:Int) := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt ax) (by omega)
    _ < (6*x)*(6*y) := Int.mul_lt_mul_of_pos_left ay (by omega)
    _ = _ := by change _=(6*6)*(x*y); ac_rfl

#print axioms bound
end MarginError
