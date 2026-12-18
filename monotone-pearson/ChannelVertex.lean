import ShortTable
namespace TripleSearch.Frame
open BlockError Coherent CorrelationKernel
open Ledger MarginRaw PatternBound Trace
open Universal


/-- Upper bound on the product of two tilted partition functions.
    A,B encode squared hyperbolic sines, C the mixed side term.
    The difference from the bound is a square. -/
theorem vertex (r A B C m d : Int) (p : C*C=B*(r+B)) :
    (A-B)*((r+A+B)*(d*d)+2*C*m*d-(A-B)*(m*m))≤(r+A)*A*(d*d) := by
  let t := A-B
  have sq := RampEnergy.sqn (t*m-C*d)
  have h : (t*m-C*d)*(t*m-C*d) =
      t*t*(m*m)-t*(2*C*m*d)+C*C*(d*d) := by
    rw [Int.sub_mul,Int.mul_sub,Int.mul_sub]
    rw [show t*m*(t*m)=t*t*(m*m) by ac_rfl,
        show C*d*(C*d)=C*C*(d*d) by ac_rfl,
        show t*m*(C*d)=t*(C*m*d) by ac_rfl,
        show C*d*(t*m)=t*(C*m*d) by ac_rfl,
        show t*(2*C*m*d)=2*(t*(C*m*d)) by ac_rfl];omega
  have eq : (r+A)*A=t*(r+A+B)+B*(r+B) := by
    unfold t
    simp only [Int.mul_add,Int.add_mul,Int.sub_mul,Int.mul_comm A r,Int.mul_comm B r,
      Int.mul_comm A B];omega
  rw [h,p] at sq
  rw [eq,Int.add_mul (t*(r+A+B)),Int.mul_sub (A-B),Int.mul_add (A-B),
    ←Int.mul_assoc (A-B) (r+A+B),←Int.mul_assoc (A-B) (A-B)]
  unfold t at *
  omega

theorem constants :
    2*(500^2-447^2)≤317^2 ∧
    500^2*25*500≤2*317^2*36*447 ∧ 5*447^2<4*500^2 := by decide

#print axioms vertex
#print axioms constants
end TripleSearch.Frame
