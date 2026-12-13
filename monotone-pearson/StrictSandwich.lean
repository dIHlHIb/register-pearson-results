import PearsonGate

namespace StrictSandwich
open PearsonGate

private theorem sqNonneg (a : Int) : 0≤a*a := by
  by_cases h : 0≤a
  · exact Int.mul_nonneg h h
  · have hn : 0≤ -a := by omega
    simpa only [Int.neg_mul_neg] using Int.mul_nonneg hn hn

private theorem monotone (p q x y : Int) {u v : Int} (le : u≤v) (pass : passes p q x y u) :
    passes p q x y v := by
  obtain ⟨pos,test⟩ := pass
  have sq : u*u≤v*v := Int.le_trans (Int.mul_le_mul_of_nonneg_left le (by omega))
    (Int.mul_le_mul_of_nonneg_right le (by omega))
  exact ⟨by omega, Int.lt_of_lt_of_le test (Int.mul_le_mul_of_nonneg_left sq (sqNonneg q))⟩

private theorem scaled (p q x y c s : Int) (pos : 0<s) :
    passes (s*p) q x y (s*c) ↔ passes p q x y c := by
  have left : ((s*p)*(s*p))*(x*y) = (s*s)*((p*p)*(x*y)) := by ac_rfl
  have right : (q*q)*((s*c)*(s*c)) = (s*s)*((q*q)*(c*c)) := by ac_rfl
  have sp := Int.mul_pos pos pos
  unfold passes
  rw [left,right]
  constructor
  · rintro ⟨hc,test⟩
    have h : s*0<s*c := by simpa using hc
    exact ⟨Int.lt_of_mul_lt_mul_left h (by omega),Int.lt_of_mul_lt_mul_left test (by omega)⟩
  · rintro ⟨hc,test⟩
    exact ⟨Int.mul_pos pos hc,Int.mul_lt_mul_of_pos_left test sp⟩

/-- Both endpoints have the same scale as the approximate covariance. -/
theorem sandwich (x y p q c proxy delta scale : Int) (hs : 0<scale)
    (lo : proxy-delta≤scale*c) (hi : scale*c≤proxy+delta) :
    (PearsonGate.passes (scale*p) q x y (proxy-delta) → PearsonGate.passes p q x y c) ∧
    (PearsonGate.passes p q x y c → PearsonGate.passes (scale*p) q x y (proxy+delta)) := by
  have eqv := scaled p q x y c scale hs
  exact ⟨fun pass => eqv.mp (monotone _ _ _ _ lo pass),
    fun pass => monotone _ _ _ _ hi (eqv.mpr pass)⟩

#print axioms sandwich
end StrictSandwich
