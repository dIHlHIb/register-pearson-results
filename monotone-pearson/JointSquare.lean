import JointScale
namespace TripleSearch.Joint
open BlockError Coherent CorrelationKernel MarginRaw PatternBound Trace

theorem tangent (a c F : Int) :
    (2*a*c)*(2*a*c)*F ≤ (a*a+c*c*F)*(a*a+c*c*F) := by
  let x := a*a
  let y := c*c*F
  have q := RampEnergy.sqn (x-y)
  rw [Int.sub_mul,Int.mul_sub,Int.mul_sub,Int.mul_comm y x] at q
  have p : (2*a*c)*(2*a*c)*F=4*(x*y) := by
    rw [show (4:Int)=2*2 by decide];unfold x y;ac_rfl
  rw [p]
  change 4*(x*y)≤(x+y)*(x+y)
  rw [Int.add_mul,Int.mul_add,Int.mul_add,Int.mul_comm y x]
  omega

theorem massPos (xs : List Band) {F : Int} (ok : ∀ r ∈ xs, Valid F r) : 0≤mass xs := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih =>
    exact Int.add_nonneg (ok _ (by simp)).1 (ih (fun r hr => ok r (by simp [hr])))

/-- With arbitrarily many ordered scales, the loss does not grow
with the length of the list. No square roots are needed. -/
theorem aggregate (xs : List Band) {b F : Int} (bp : 2≤b) (fp : 0≤F)
    (ok : ∀ r ∈ xs, Valid F r) (ord : xs.Pairwise (Apart b)) :
    b*b*(mass xs*mass xs)≤(b+8)*(b+8)*F := by
  let a := b*mass xs
  let c := b+8
  have ap : 0≤a := Int.mul_nonneg (by omega) (massPos xs ok)
  have cp : 0<c := by unfold c;omega
  have q := Int.mul_nonneg (RampEnergy.sqn c) fp
  rw [show b*b*(mass xs*mass xs)=a*a by unfold a;ac_rfl]
  change a*a≤c*c*F
  by_cases z : a=0
  · rw [z,Int.zero_mul];exact q
  have rp := Int.add_pos_of_pos_of_nonneg (Int.mul_pos (show 0<a by omega) (show 0<a by omega)) q
  have t := rational xs bp ok ord (Int.mul_nonneg
    (Int.mul_nonneg (show (0:Int)≤2 by decide) ap) (Int.le_of_lt cp)) rp (tangent a c F)
  rw [show b*(2*a*c*mass xs)=c*(2*(a*a)) by unfold a;ac_rfl] at t
  have u := Int.le_of_mul_le_mul_left t cp
  omega

#print axioms tangent
#print axioms aggregate
end TripleSearch.Joint
