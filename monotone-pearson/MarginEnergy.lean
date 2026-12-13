import MarginRows

/-! Compare the variance of a bounded-step sequence to that of a ramp
    without making any assumption on its first sample. -/
namespace MarginEnergy
open BlockError CorrelationKernel MarginRows

private theorem totalSub (w : Nat) (x y : Seq) :
    total w (fun i => x i-y i)=total w x-total w y := by
  induction w with
  | zero => rfl
  | succ w ih => simp only [total,ih]; omega

private theorem totalMul (w : Nat) (x : Seq) (c : Int) :
    total w (fun i => c*x i)=c*total w x := by
  induction w with
  | zero => simp [total]
  | succ w ih => simp only [total,ih,Int.mul_add]

private theorem expand (w : Nat) (x r : Seq) :
    let y := fun i => x i-4*r i
    cov w y y=cov w x x-8*cov w y r-16*cov w r r := by
  simp only [cov,Int.sub_mul,Int.mul_sub,Int.mul_assoc,
    show ∀ i, x i*(4*r i)=4*(x i*r i) from fun i => by ac_rfl,
    show ∀ i, r i*x i=x i*r i from fun i => by ac_rfl,
    show ∀ i, r i*(4*r i)=4*(r i*r i) from fun i => by ac_rfl,totalSub,totalMul]
  simp only [Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]
  simp only [← Int.mul_assoc]
  simp only [show ∀ a b : Int, (w:Int)*a*b=a*((w:Int)*b) from fun _ _ => by ac_rfl]
  have reorder (a b : Int) : 4*((w:Int)*a)*b=4*(a*((w:Int)*b)) := by ac_rfl
  simp only [reorder]
  omega

theorem sharpUpper {x : Seq} {W : Nat} (st : Steps x W) :
    12*cov W x x ≤ 25*((W:Int)*weight W) := by
  let r : Seq := fun i => i
  let y : Seq := fun i => x i-4*r i
  have small : gentle W y := by
    intro i hi
    have := st i hi
    dsimp [y,r]
    omega
  have steps : gentle W r := by intro i _; dsimp [r]; omega
  have a := residualBound W y y small small
  have b := residualBound W y r small steps
  have c : 12*cov W r r=(W:Int)*weight W := rampExact W
  have d : cov W y y=cov W x x-8*cov W y r-16*cov W r r := expand W x r
  omega

theorem upper {x : Seq} {W : Nat} (wp : 2≤W) (st : Steps x W) :
    0<cov W x x ∧ cov W x x≤(W:Int)^4*25 := by
  have a := steepVariance W x st.steep
  have b := sharpUpper st
  have h : (W:Int)<(W:Int)^3 := by
    have lo : 1<W^2 := Nat.lt_of_lt_of_le wp (Nat.le_pow (by decide : 0<2))
    have lt := Nat.mul_lt_mul_of_pos_right lo (show 0<W by omega)
    rw [Nat.one_mul,←Nat.pow_succ] at lt
    rw [←Int.natCast_pow]; exact Int.ofNat_lt.mpr lt
  have pw : 0<(W:Int) := by omega
  have pos := Int.mul_pos pw (show 0<weight W by unfold weight; omega)
  have le : (W:Int)*weight W ≤ (W:Int)^4 := by
    rw [weight,Int.pow_succ _ 3,Int.mul_comm _ (W:Int)]
    exact Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  rw [Int.mul_comm _ 25]
  omega

#print axioms sharpUpper
#print axioms upper
end MarginEnergy
