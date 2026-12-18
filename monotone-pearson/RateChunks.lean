import RateTruncate
namespace TripleSearch.Frame
open BlockError Coherent CorrelationKernel
open Ledger MarginRaw PatternBound Trace
open Universal


/-- Only tests on at most T pieces of total length at most T*L are
    required, even though the final number and lengths are arbitrary. -/
theorem rateReduction {x y : Seq} {n k L T : Nat} {A P V : Int}
    (b : uniformSum x A) (a : 0≤A)
    (w : 48*(A*A)≤(L:Int)*P) (q : 0≤P) (p : AP y n k)
    (c : ChunkPrices x T L V) (s : 0≤V) (t : 0<T) :
    ∃ u v : Int, Universal.inner x y n=u+v ∧
      (T:Int)*(u*u)≤V*(fee T k:Int)*Universal.energy y n ∧
      v*v≤(k:Int)*P*Universal.energy y n := by
  obtain ⟨z,h,r,g⟩ := truncateAP b a w q p
  have loc := shortChunks c s t h
  exact ⟨Universal.inner x z n,Universal.inner x y n-Universal.inner x z n,
    by omega,Int.le_trans loc
      (Int.mul_le_mul_of_nonneg_left r (Int.mul_nonneg s (by omega))),g⟩


#print axioms rateReduction
end TripleSearch.Frame
