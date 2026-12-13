import OutputBudget

/-! Eliminate the freely chosen bin count directly over the integers.
    When the run count is large, a bin count proportional to it must
    fail the fourth-power test. The exact bound controls two more powers. -/
namespace PartExponent

theorem sixth {K R mass forced G : Nat} (rp : 0<R) (gp : 0<G)
    (size : mass≤16*R^2) (edge : forced≤48*R)
    (exactBound : K≤5*(1+mass+forced))
    (approx : ∀ B : Nat, 0<B → mass*G≤B^4 → K≤5*(1+65*B+forced)) :
    K^6≤(2000*R)^6*G := by
  by_cases small : K≤2000*R
  · exact Nat.le_trans (Nat.pow_le_pow_left small 6) (Nat.le_mul_of_pos_right _ gp)
  have two : 2≤R := by
    apply Nat.le_of_not_gt
    intro below
    have one : R=1 := by omega
    rw [one,Nat.one_pow] at size
    omega
  have square : R+R≤R^2 := by
    rw [Nat.pow_two,←Nat.mul_two]
    exact Nat.mul_le_mul_left _ two
  let B := K/1000
  have step : K≤2000*B := by unfold B; omega
  have tight : 4*B≤R^2 := by unfold B; omega
  have fail : B^4≤mass*G := by
    apply Nat.le_of_not_gt
    intro pass
    have := approx B (by unfold B; omega) (Nat.le_of_lt pass)
    unfold B at this
    omega
  have extra := Nat.pow_le_pow_left tight 2
  rw [Nat.mul_pow,←Nat.pow_mul] at extra
  have combine : B^6≤R^6*G := by
    calc
      _ = B^4*B^2 := Nat.pow_add B 4 2
      _ ≤ (16*R^2*G)*B^2 :=
          Nat.mul_le_mul_right _ (Nat.le_trans fail (Nat.mul_le_mul_right G size))
      _ = (R^2*G)*(4^2*B^2) := by change (16*R^2*G)*B^2=(R^2*G)*(16*B^2); ac_rfl
      _ ≤ (R^2*G)*R^4 := Nat.mul_le_mul_left _ extra
      _ = _ := by rw [show R^6=R^2*R^4 from Nat.pow_add R 2 4]; ac_rfl
  apply Nat.le_trans (Nat.pow_le_pow_left step 6)
  rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ combine

#print axioms sixth
end PartExponent
