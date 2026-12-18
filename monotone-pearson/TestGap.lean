import TestPrice
namespace TripleSearch.Frame
open BlockError Coherent CorrelationKernel
open Ledger MarginRaw PatternBound Trace
open Universal


namespace TestPeriod

/-- Equalize the two affine upper estimates with integral weights.
    r,s are the low and high uniform-source caps. The other caps
    are z and b. The gap has numerator (s-r)(s-b). -/
theorem mixed {r s b z x y : Int} (a : r<s) (p : b<s) (q : b<z)
    (cases : (x≤r ∧ y≤z) ∨ (x≤s ∧ y≤b)) :
    (z-b)*x+(s-r)*y≤(z-b)*s+(s-r)*b ∧
    (z-b)*s+(s-r)*b<((z-b)+(s-r))*s := by
  have k := Int.le_of_lt (Int.sub_pos_of_lt q)
  have t := Int.sub_pos_of_lt a
  constructor
  · rcases cases with ⟨l,w⟩|⟨l,w⟩
    · have h := Int.add_le_add (Int.mul_le_mul_of_nonneg_left l k)
        (Int.mul_le_mul_of_nonneg_left w (Int.le_of_lt t))
      rw [show (z-b)*r+(s-r)*z=(z-b)*s+(s-r)*b by
        simp only [Int.sub_mul,Int.mul_comm z r,Int.mul_comm s b,Int.mul_comm z s,
          Int.mul_comm b r];omega] at h
      exact h
    exact Int.add_le_add (Int.mul_le_mul_of_nonneg_left l k)
      (Int.mul_le_mul_of_nonneg_left w (Int.le_of_lt t))
  · rw [Int.add_mul]
    exact Int.add_lt_add_left (Int.mul_lt_mul_of_pos_left p t) _

theorem oddDecrease (k : Int) :
    (2*k+1)*(2*k+2)^2 - (2*k+3)*(2*k+1)^2 = 2*k+1 := by
  simp only [Int.pow_succ,Int.pow_zero,Int.one_mul,Int.mul_one,Int.add_mul,Int.mul_add,
    Int.mul_assoc,Int.mul_left_comm k 2,Int.mul_left_comm k 3,Int.mul_comm k 2,Int.mul_comm k 3]
  omega

end TestPeriod

#print axioms TestPeriod.mixed
#print axioms TestPeriod.oddDecrease
end TripleSearch.Frame
