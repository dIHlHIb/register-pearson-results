import EntropyVariance
namespace TripleSearch.Universal
open BlockError Coherent CorrelationKernel MarginRaw PatternBound Trace

/-- Finite-table form of the conditional loss estimate. Here z is the
signed predictor X Z and ell denotes local relative entropy in the
same units as p after rational lower approximation. -/
theorem deficit (p z ell : Seq) (n : Nat) (s d C R : Int)
    (bounds : ∀ i, i<n → 0≤p i ∧ p i≤C)
    (avg : total n p=n*d) (mom : energy z n=n*s)
    (four : energy (sq z) n≤3*(n*(s*s))) (sp : 0≤s) (rp : 0≤R)
    (h : 2*(d*(C-d))≤R*R) (dp : 0≤d)
    (ep : ∀ i, i<n → 0≤ell i)
    (div : ∀ i, i<n → 3*((p i-d)*(p i-d))≤2*ell i*(2*d+p i)) :
    let a := inner (centered p d) z n
    3*(a*a)≤2*total n ell*((3*d+R)*(n*s)) := by
  have b := momentBudget p z n s d C R bounds avg mom four sp rp h
  have w : ∀ i, i<n → 0≤2*d+p i := by
    intro i hi
    have := (bounds i hi).1
    omega
  have a := chargeTable ell (fun i => 2*d+p i) (centered p d) z n div ep w
  exact Int.le_trans a (Int.mul_le_mul_of_nonneg_left b
    (by have := PatternBound.nonneg n ell ep;omega))

/-- Fixed rational comparisons used at the two ends of the argument. -/
theorem constants :
    (4:Nat)*248*2000^2 > 1000*1991^2 ∧
    3*(2000-12*9)>2000 ∧
    (3*99^2+100^2)*2000<1991*(4*99*100) ∧
    81*(100^2-99^2)^2*5000 < 256*99^3*100 ∧
    1991*(1991*5000-2000)*100 > 99*2000^2*5000 ∧
    4*(3+20)*63*100^2 < 3*99^2*199*10 := by decide

#print axioms deficit
#print axioms constants
end TripleSearch.Universal
