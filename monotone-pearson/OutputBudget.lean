import Combined

/-! Arithmetic for the output exponent of the ten-slot-per-input family.
    The reciprocal of its certified gap is twice the cubed window width. -/
namespace OutputBudget

private theorem windowBound (m : Nat) (mp : 0<m) : Combined.width m 10≤4409600*m^2 := by
  have pos : 0<m*m := Nat.mul_pos mp mp
  unfold Combined.width
  rw [Nat.pow_two]
  omega

private theorem reciprocalBound (m : Nat) (mp : 0<m) :
    2*(Combined.width m 10)^3≤(2*4409600^3)*m^6 := by
  calc
    _ ≤ 2*(4409600*m^2)^3 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (windowBound m mp) _)
    _ = _ := by rw [Nat.mul_pow,←Nat.pow_mul,Nat.mul_assoc]

/-- For every exponent a/b strictly below 1/6 and every prefactor C,
    the m-squared output exceeds C*m times the reciprocal gap to that power.
    Both sides have been raised to b so the statement uses only integers. -/
theorem witness (a b C : Nat) (below : 6*a<b) :
    ∃ m : Nat, 0<m ∧ (C*m)^b*(2*(Combined.width m 10)^3)^a < (m*m)^b := by
  let H : Nat := 2*4409600^3
  let A := C^b*H^a
  let m := A+1
  have gain : A<m := by unfold m; omega
  have pos : 0<m := Nat.zero_lt_of_lt gain
  refine ⟨m,pos,?_⟩
  calc
    _ ≤ (C*m)^b*(H*m^6)^a :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (reciprocalBound m pos) _)
    _ = A*m^(b+6*a) := by
      rw [Nat.mul_pow,Nat.mul_pow,Nat.pow_add,Nat.pow_mul]
      unfold A
      ac_rfl
    _ < m^(b+6*a+1) := by
      rw [Nat.pow_succ,Nat.mul_comm (m^(b+6*a))]
      exact Nat.mul_lt_mul_of_pos_right gain (Nat.pow_pos pos)
    _ ≤ m^(b+b) := Nat.pow_le_pow_right pos (by omega)
    _ = (m*m)^b := by rw [Nat.pow_add,Nat.mul_pow]

/-- The two output bounds combine at exponent 1/6. -/
theorem outputBound (K R b : Nat) (rows : K≤R^2) (gap : K^4≤R^2*b^6) : K≤R*b := by
  by_cases small : R≤b
  · exact Nat.le_trans rows (by rw [Nat.pow_two]; exact Nat.mul_le_mul_left _ small)
  · have square := Nat.pow_le_pow_left (show b≤R by omega) 2
    have bound : R^2*b^6≤(R*b)^4 := by
      calc
        _ = (R^2*b^4)*b^2 := by rw [show 6=4+2 by decide,Nat.pow_add,Nat.mul_assoc]
        _ ≤ (R^2*b^4)*R^2 := Nat.mul_le_mul_left _ square
        _ = _ := by
          rw [Nat.mul_pow,show R^4=R^2*R^2 by rw [←Nat.pow_add]]
          ac_rfl
    apply Nat.le_of_not_gt
    intro bad
    have strict := Nat.pow_lt_pow_left bad (by decide : (4:Nat)≠0)
    exact (Nat.not_lt_of_ge (Nat.le_trans gap bound)) strict

/-- An arbitrary integer upper bound on the reciprocal gap may be rounded
    up to an integer sixth power before applying the output bound. -/
theorem fromGap (K R gap b : Nat) (rows : K≤R^2) (fourth : K^4≤R^2*gap)
    (root : gap≤b^6) : K≤R*b :=
  outputBound K R b rows (Nat.le_trans fourth (Nat.mul_le_mul_left _ root))

#print axioms witness
#print axioms outputBound
#print axioms fromGap
end OutputBudget
