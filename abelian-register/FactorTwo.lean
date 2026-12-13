import Counting

/-! Exact floor bound. The middle range requires keeping the integer
    rounding error when the quotient is one. -/
namespace FactorTwo

private theorem parabola (g r : Nat) (lo : g ≤ r) (hi : r ≤ 2*g) :
    (r+1)*(2*g-r) ≤ (g+1)*g := by
  let d := r-g
  let k := 2*g-r
  have rk : r+1 = g+1+d := by unfold d; omega
  have paid : d*k ≤ d*(g+1) :=
    Nat.mul_le_mul_left d (show k ≤ g+1 by unfold k; omega)
  change (r+1)*k ≤ (g+1)*g
  rw [rk, Nat.add_mul]
  calc (g+1)*k+d*k ≤ (g+1)*k+d*(g+1) := Nat.add_le_add_left paid _
       _ = (g+1)*(k+d) := by rw [Nat.mul_add (g+1) k d, Nat.mul_comm d (g+1)]
       _ = _ := by rw [show k+d=g by unfold k d; omega]

private theorem many (g l r q : Nat) (hg : 3 ≤ g) (lo : g ≤ r) (hi : r < 2*g)
    (hq : 2 ≤ q) (lt : l*g < (q+1)*(r+1)) :
    l*(2*g-r) ≤ 2*g*q := by
  let k := 2*g-r
  have curve := parabola g r lo (by omega)
  change (r+1)*k ≤ (g+1)*g at curve
  have factor : 3*(g+1) ≤ 4*g := by omega
  have shape : 3*((r+1)*k) ≤ 4*(g*g) := by
    calc 3*((r+1)*k) ≤ 3*((g+1)*g) := Nat.mul_le_mul_left _ curve
         _ = (3*(g+1))*g := by ac_rfl
         _ ≤ (4*g)*g := Nat.mul_le_mul_right g factor
         _ = _ := by ac_rfl
  have paid : 2*(l*g) ≤ 3*q*(r+1) := by
    calc 2*(l*g) ≤ 2*((q+1)*(r+1)) := Nat.mul_le_mul_left 2 (by omega)
         _ = (2*(q+1))*(r+1) := by ac_rfl
         _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < 3*(r+1))
  calc l*k*(3*(r+1)) = l*(3*((r+1)*k)) := by ac_rfl
       _ ≤ l*(4*(g*g)) := Nat.mul_le_mul_left l shape
       _ = (2*g)*(2*(l*g)) := by change l*((2*2)*(g*g)) = _; ac_rfl
       _ ≤ (2*g)*(3*q*(r+1)) := Nat.mul_le_mul_left _ paid
       _ = _ := by ac_rfl

theorem point (g l r : Nat) (hg : 2 ≤ g) (hl : 2 ≤ l) :
    2*g*((l*g)/(r+1)) + l*r ≥ 2*g*l := by
  let q := l*g/(r+1)
  change 2*g*l ≤ 2*g*q+l*r
  by_cases small : r < g
  · have full : l ≤ q := (Nat.le_div_iff_mul_le (Nat.zero_lt_succ r)).mpr
      (Nat.mul_le_mul_left _ (by omega))
    have := Nat.mul_le_mul_left (2*g) full
    omega
  by_cases large : 2*g ≤ r
  · have := Nat.mul_le_mul_left l large
    rw [Nat.mul_comm l (2*g)] at this
    omega
  by_cases edge : g=2
  · subst g
    have choices : r=2 ∨ r=3 := by omega
    rcases choices with rfl|rfl <;> unfold q <;> omega
  have lt : l*g < (q+1)*(r+1) :=
    (Nat.div_lt_iff_lt_mul (Nat.zero_lt_succ r)).mp (Nat.lt_succ_self q)
  by_cases hq : 2 ≤ q
  · have linear := many g l r q (by omega) (by omega) (by omega) hq lt
    have eq : l*(2*g-r)+l*r = 2*g*l := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega : r ≤ 2*g), Nat.mul_comm]
    omega
  have base := Nat.mul_le_mul_right g hl
  have positive : 1 ≤ q := (Nat.le_div_iff_mul_le (Nat.zero_lt_succ r)).mpr (by omega)
  have eq : q=1 := by omega
  rw [eq] at lt ⊢
  have cap : l*g < 4*g := by omega
  have lsmall : l < 4 := Nat.lt_of_mul_lt_mul_right cap
  have choices : l=2 ∨ l=3 := by omega
  rcases choices with rfl|rfl <;> omega

#print axioms point
end FactorTwo
