import WaveBounds
namespace TripleSearch.Frame
open BlockError Coherent CorrelationKernel
open Ledger MarginRaw PatternBound Trace
open Universal


namespace Phase

theorem interpolate {A B u v c r : Int} (l : A-r ≤ c) (h : B+r ≤ c)
    (a : 0≤u) (b : 0≤v) :
    A*u+B*v≤c*(u+v)+r*(u-v) := by
  have x := Int.mul_le_mul_of_nonneg_right l a
  have y := Int.mul_le_mul_of_nonneg_right h b
  rw [Int.sub_mul] at x
  rw [Int.add_mul] at y
  rw [Int.mul_add,Int.mul_sub];omega

/-- Shared endpoints cost one extra allowance, regardless of
    the number or lengths of affine segments. -/
theorem phaseBudget (n : Nat) (a p : Seq) (c : Int)
    (h : ∀ i, i<n → a i≤c+(p (i+1)-p i)) (b : p n-p 0≤c) :
    total n a≤((n:Int)+1)*c := by
  have t (k : Nat) (l : k≤n) :
      total k a≤(k:Int)*c+(p k-p 0) := by
    induction k with
    | zero => simp [total]
    | succ k ih =>
      have := ih (by omega)
      have := h k (by omega)
      rw [total,Int.natCast_succ,Int.add_mul,Int.one_mul]
      omega
  have := t n (by omega)
  rw [Int.add_mul,Int.one_mul];omega

/-- The lag-d autocorrelation formula follows by adding one term,
    at fixed m and d. Here F is three times the partial sum. -/
def partialLag (m d k : Int) :=
  2*k*(k-1)*(2*k-1)+6*k*(k-1)*(1-m+d)+3*k*(1-m)*(1-m+2*d)

theorem lagStep (m d k : Int) :
    partialLag m d (k+1)=partialLag m d k+3*(2*k+1-m)*(2*k+1-m+2*d) := by
  simp only [partialLag,Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,
    Int.one_mul,Int.mul_one,Int.mul_assoc,Int.mul_left_comm k d,Int.mul_left_comm k m,
    Int.mul_left_comm m d,Int.mul_comm k d,Int.mul_comm k m,Int.mul_comm m d,
    Int.mul_left_comm k 2,Int.mul_left_comm m 2,Int.mul_left_comm d 2,
    Int.mul_comm k 2,Int.mul_comm m 2,Int.mul_comm d 2]
  omega

theorem lagSum (m d : Int) (n : Nat) :
    3 * total n (fun i => (2*(i:Int)+1-m)*(2*(i:Int)+1-m+2*d)) =
    partialLag m d n := by
  induction n with
  | zero => simp [total,partialLag]
  | succ k ih =>
    rw [total,Int.mul_add,ih,Int.natCast_succ,lagStep,Int.mul_assoc 3]

theorem lagValue (m d : Int) :
    partialLag m d (m-d)=m*(m*m-1)+(1-3*m*m)*d+2*(d*(d*d)) := by
  simp only [partialLag,Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,
    Int.one_mul,Int.mul_one,Int.mul_assoc,Int.mul_left_comm m d,Int.mul_comm m d,
    Int.mul_left_comm m 2,Int.mul_left_comm d 2,Int.mul_comm m 2,Int.mul_comm d 2]
  omega

end Phase

#print axioms Phase.interpolate
#print axioms Phase.phaseBudget
#print axioms Phase.lagStep
#print axioms Phase.lagSum
#print axioms Phase.lagValue
end TripleSearch.Frame
