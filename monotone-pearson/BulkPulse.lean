import BulkOracle
namespace TripleSearch

namespace Bulk

/-- The two extremal energies are 2(1-p)^2 and 4(1+p)^2/5.
C is the reduced price equation after clearing the common denominator. -/
def C (k p : Int) := 3*(p*p)-14*(k*p)+3*(k*k)

theorem intersection (k p : Int) :
    10*((k-p)*(k-p))-4*((k+p)*(k+p))=2*C k p := by
  unfold C
  simp only [Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,Int.mul_comm p k]
  omega

theorem slope (k p : Int) :
    4*((k+p)*(k+p))-10*((k-p)*(k-p))= -2*C k p := by
  have := intersection k p
  omega

/-- p/k is the crossing coordinate. Weight (k+p)/(2k) on the
four-site cycle makes the linear term in the deviation y vanish. -/
theorem pulseLower (k p y : Int) :
    10*(k-p)*((k-p-y)*(k-p-y)-(k-p)*(k-p)) +
    4*(k+p)*((k+p+y)*(k+p+y)-(k+p)*(k+p)) =
    (14*k-6*p)*(y*y)-4*(C k p*y) := by
  rw [(FourPhase.delta (k-p) y).2,(FourPhase.delta (k+p) y).1]
  have u := congrArg (fun a => 2*(a*y)) (slope k p)
  dsimp only at u
  rw [Int.sub_mul,Int.mul_sub] at u
  rw [Int.mul_sub (10*(k-p)),Int.mul_add (4*(k+p))]
  rw [show 10*(k-p)*(2*((k-p)*y))=2*(10*((k-p)*(k-p))*y) by ac_rfl,
    show 4*(k+p)*(2*((k+p)*y))=2*(4*((k+p)*(k+p))*y) by ac_rfl,
    show 4*(C k p*y)= -(2*(-2*C k p*y)) by
      simp only [Int.mul_assoc]; omega]
  have h : 14*k-6*p=10*(k-p)+4*(k+p) := by omega
  rw [h,Int.add_mul (10*(k-p))]
  omega

theorem priceUpper (k p y : Int) (scale : 3*y=14*p-3*k) :
    10*(k-2*p+y)=4*(k+2*p+y) := by omega

theorem bracketing :
    0<C 100000 22514 ∧ C 100000 22516<0 ∧ 5*(100000-22516)*(100000-22516)>
      3*(100000:Int)*100000 := by decide

#print axioms intersection
#print axioms slope
#print axioms pulseLower
#print axioms priceUpper
#print axioms bracketing
end Bulk
end TripleSearch
