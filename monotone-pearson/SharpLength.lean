import TraceCatalogue
namespace TripleSearch.Lag
open BlockError Coherent CorrelationKernel MarginRaw PatternBound Trace

/-- The integer step below 3h matters. The continuous stationary
point alone would give an incorrect sharp upper bound. -/
theorem factor (n h : Int) :
    4*h*n*(n*n-1)-3*(9*(h*h)-1)*((n-h)*(n-h)) =
    (n-3*h)*((n-3*h)*(4*h*n-3*h*h+3)+8*h) := by
  simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.one_mul,Int.mul_one,
    Int.mul_assoc,Int.mul_left_comm n h,Int.mul_left_comm n 3,Int.mul_left_comm n 4,
    Int.mul_left_comm n 9,Int.mul_left_comm n 8,Int.mul_left_comm h 3,Int.mul_left_comm h 4,
    Int.mul_left_comm h 9,Int.mul_left_comm h 8,Int.mul_comm n h,Int.mul_comm n 3,
    Int.mul_comm h 3]
  omega

theorem sharp (n h : Int) (hp : 1≤h) (large : 2*h≤n) :
    3*(9*(h*h)-1)*((n-h)*(n-h))≤4*h*n*(n*n-1) ∧
    (3*(9*(h*h)-1)*((n-h)*(n-h))=4*h*n*(n*n-1) →
      n=3*h ∨ (h=1 ∧ n=2)) := by
  let a := 4*h*n-3*h*h+3
  have e : a-8*h=4*(h*(n-2*h))+(h-1)*(5*h-3) := by
    unfold a
    simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_assoc,Int.one_mul,
      Int.mul_left_comm h 2,Int.mul_left_comm h 5,Int.mul_comm h 3]
    omega
  have u := Int.mul_nonneg (show 0≤h by omega) (show 0≤n-2*h by omega)
  have v := Int.mul_nonneg (show 0≤h-1 by omega) (show 0≤5*h-3 by omega)
  have lo : 8*h≤a := by omega
  have f := factor n h
  change _=(n-3*h)*((n-3*h)*a+8*h) at f
  rcases Int.lt_trichotomy n (3*h) with t|t|t
  · have neg := Int.mul_le_mul_of_nonneg_right (show n-3*h≤ -1 by omega) (show 0≤a by omega)
    rw [Int.neg_mul,Int.one_mul] at neg
    have pos := Int.mul_nonneg (show 0≤ -(n-3*h) by omega) (show 0≤ -((n-3*h)*a+8*h) by omega)
    rw [Int.neg_mul_neg] at pos
    refine ⟨by omega,?_⟩
    intro eq
    have z := Int.mul_eq_zero.mp
      (show (n-3*h)*((n-3*h)*a+8*h)=0 by omega)
    by_cases s : h=1
    · omega
    have := Int.mul_pos (show 0<h-1 by omega) (show 0<5*h-3 by omega)
    omega
  · subst n;rw [Int.sub_self,Int.zero_mul] at f;omega
  · have pos := Int.mul_pos (show 0<n-3*h by omega) (show 0<a by omega)
    have := Int.mul_pos (show 0<n-3*h by omega) (show 0<(n-3*h)*a+8*h by omega)
    omega

#print axioms factor
#print axioms sharp
end TripleSearch.Lag
