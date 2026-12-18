import SexticMoment
namespace TripleSearch.Frame
open BlockError Coherent CorrelationKernel
open Ledger MarginRaw PatternBound Trace
open Universal


def raw (x : Int) (f : Seq) (j : Nat) : Seq := fun i => x^(6-j)*(f i)^j

theorem highMoment (x : Int) (f : Seq) (n : Nat) (p : 0≤x) (u : ∀ i, i<n → 0≤f i)
    (a b : Int) (s : 0≤a) (small : 5*b≤2*a)
    (two : total n (raw x f 2)=n*x^6)
    (four : total n (raw x f 4)=3*(n*x^6)-2*a)
    (six : total n (raw x f 6)=15*(n*x^6)-30*a+16*b) :
    250*total n (raw x f 1)≤223*(n*x^6) := by
  apply momentCharge _ a b _ _ _ (Int.mul_nonneg (by omega) (Int.pow_nonneg p)) s small four six
  let g : Seq := fun i => 5978599552511*x^6-18465128233300*raw x f 1 i+
    15575060737500*raw x f 2 i-2946800000000*raw x f 4 i+250000000000*raw x f 6 i
  have h : 0≤total n g := by
    apply nonneg;intro i l
    simpa [g,raw,show f i ^ 1=f i by rw [Int.pow_succ,Int.pow_zero,Int.one_mul]] using singleCharge x (f i) p (u i l)
  unfold g at h
  rw [Carrier.add,Carrier.sub,Carrier.add,Carrier.sub,PatternBound.left,Carrier.flat,
    PatternBound.left,PatternBound.left,PatternBound.left,PatternBound.left,two] at h
  exact h

#print axioms highMoment
end TripleSearch.Frame
