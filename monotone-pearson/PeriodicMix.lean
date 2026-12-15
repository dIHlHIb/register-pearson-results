import CurveControl
namespace TripleSearch

namespace Repetition

/-- z=a/k. The two lower energies in units of 8k². The second
also carries its piece count factor d+2. The price is in units of 4k². -/
def wave (k a : Int) := 9*(k*k)+4*(a*a)
def seam (d k a : Int) := 20*(k*k)+d*((3*k-2*a)*(3*k-2*a))
def price4 (d k a : Int) := 4*(a*a)+6*(d*(a*k))-k*k

theorem squareGap (k a : Int) :
    (3*k-2*a)*(3*k-2*a) = 9*(k*k)-12*(a*k)+4*(a*a) := by
  rw [Int.sub_mul,Int.mul_sub,Int.mul_sub]
  rw [show 3*k*(3*k)=3*3*(k*k) by ac_rfl,
      show 3*k*(2*a)=3*2*(a*k) by ac_rfl,
      show 2*a*(3*k)=3*2*(a*k) by ac_rfl,
      show 2*a*(2*a)=2*2*(a*a) by ac_rfl]
  omega

theorem saddlePrice (d k a : Int) :
    seam d k a = (d+2)*wave k a-2*price4 d k a := by
  unfold seam wave price4
  rw [squareGap]
  simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.mul_left_comm d 9,
    Int.mul_left_comm d 12,Int.mul_left_comm d 4]
  omega

theorem mixMass (d k a : Int) (pd : 0<d) (pk : 0<k) (pa : 0≤a)
    (hi : 3*(d*a)≤k) :
    0≤d*(3*k-2*a) ∧ 0≤2*a*(d+2) ∧
    d*(3*k-2*a)+2*a*(d+2)=3*(d*k)+4*a := by
  have pos := Int.mul_le_mul_of_nonneg_right (show 1≤d by omega) pa
  have q := Int.mul_nonneg (Int.le_of_lt pd) (show 0≤3*k-2*a by omega)
  have r := Int.mul_nonneg (show 0≤2*a by omega) (show 0≤d+2 by omega)
  refine ⟨q,r,?_⟩
  rw [Int.mul_sub,Int.mul_add,Int.mul_left_comm d 3,Int.mul_left_comm d 2,
    Int.mul_assoc 2 a d,Int.mul_comm a d,Int.mul_comm (2*a) 2]
  omega

theorem waveDiff (k a y : Int) :
    wave k (a+y)-wave k a=4*(y*y)+8*(a*y) := by
  unfold wave
  simp only [Int.add_mul,Int.mul_add,Int.mul_comm y a]
  omega

theorem seamDiff (d k a y : Int) :
    seam d k (a+y)-seam d k a=d*(4*(y*y)-4*((3*k-2*a)*y)) := by
  unfold seam
  rw [squareGap,squareGap]
  simp only [Int.add_mul,Int.sub_mul,Int.mul_assoc,Int.mul_add,Int.mul_sub,
    Int.mul_comm y a,Int.mul_comm y k,Int.mul_left_comm d 12,Int.mul_left_comm d 4,
    Int.mul_left_comm d 3,Int.mul_left_comm d 2]
  omega

/-- Exact lower support on every contrast, after shifting the
one-dimensional moment by y. The excess is a single square. -/
theorem mixIdentity (d k a y : Int) :
    d*(3*k-2*a)*(wave k (a+y)-wave k a) +
    2*a*(seam d k (a+y)-seam d k a) = 12*(d*(k*(y*y))) := by
  rw [waveDiff,seamDiff,Int.mul_add,Int.mul_sub d (4*(y*y)),Int.mul_sub (2*a)]
  rw [show d*(3*k-2*a)*(8*(a*y))=2*a*(d*(4*((3*k-2*a)*y))) by
    rw [show (8:Int)=2*4 by decide]; ac_rfl]
  rw [show d*(3*k-2*a)*(4*(y*y))=4*(d*((3*k-2*a)*(y*y))) by ac_rfl,
      show 2*a*(d*(4*(y*y)))=8*(d*(a*(y*y))) by
        rw [show (8:Int)=2*4 by decide]; ac_rfl]
  rw [Int.sub_mul,Int.mul_assoc 3,Int.mul_assoc 2 a (y*y),Int.mul_sub d,
    Int.mul_left_comm d 3,Int.mul_left_comm d 2]
  omega

#print axioms squareGap
#print axioms saddlePrice
#print axioms mixMass
#print axioms waveDiff
#print axioms seamDiff
#print axioms mixIdentity
end Repetition
end TripleSearch
