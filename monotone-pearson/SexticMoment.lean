import SexticRay
namespace TripleSearch.Frame
open BlockError Coherent CorrelationKernel
open Ledger MarginRaw PatternBound Trace
open Universal


/-- Cleared-denominator moments. Here m is the number of samples
    times the sixth power of the RMS scale. -/
theorem momentCharge (m a b r t v : Int) (p : 0≤m) (s : 0≤a)
    (small : 5*b≤2*a) (four : r=3*m-2*a) (six : t=15*m-30*a+16*b)
    (poly : 0≤5978599552511*m-18465128233300*v+15575060737500*m
       -2946800000000*r+250000000000*t) : 250*v≤223*m := by omega

theorem singleCharge (x y : Int) (p : 0≤x) (s : 0≤y) :
    0≤5978599552511*x^6-18465128233300*(x^5*y)+15575060737500*(x^4*y^2)
       -2946800000000*(x^2*y^4)+250000000000*y^6 := by
  have h := sexticPositive x y p s
  simp only [sextic,form,List.length_cons,List.length_nil,Int.mul_add,Int.mul_zero,
    Int.zero_mul,Int.pow_zero,Int.mul_one,Int.add_zero,Int.zero_add] at h
  apply Int.le_trans h
  simp only [Int.pow_succ,Int.pow_zero,Int.one_mul,Int.mul_one,Int.neg_mul,Int.mul_neg]
  simp only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
  omega


#print axioms singleCharge
#print axioms momentCharge
end TripleSearch.Frame
