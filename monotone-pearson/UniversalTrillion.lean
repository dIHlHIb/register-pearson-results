import UniversalCommon
namespace TripleSearch.Universal
open BlockError Coherent CorrelationKernel MarginRaw PatternBound Trace

private theorem price {A U x y : Int}
    (pos : 0<A) (num : 50000*U≤5021200000000*(A*A)) (yp : 0≤y)
    (cap : 2*(x*A*(x*A))≤U*y) :
    100000*(x*x) ≤ 5021200000000*y := by
  have a := Int.mul_le_mul_of_nonneg_left cap (show (0:Int)≤50000 by decide)
  have b := Int.mul_le_mul_of_nonneg_right num yp
  apply Int.le_of_mul_le_mul_right _ (Int.mul_pos pos pos)
  rw [←Int.mul_assoc (50000:Int) U] at a
  rw [show 50000*(2*(x*A*(x*A)))=100000*(x*x)*(A*A) by
    rw [show (100000:Int)=50000*2 by decide];ac_rfl] at a
  rw [show 5021200000000*(A*A)*y=5021200000000*y*(A*A) by ac_rfl] at b
  exact Int.le_trans a b

/-- No expansion of the word is required for this numerical consequence. -/
theorem trillion :
    ∃ b : Seq, signs b ∧ ∀ x y n C Y, signs x → Ledger.AP y n 100000000 → 0≤Y →
      obeys x y b n 1100285934236 C Y →
      100000*(Y*Y) ≤ 5021200000000*energy y n := by
  obtain ⟨b,sb,cap⟩ := hardWord 39 387150390 1420 41461940552997
    852551802333685825397 (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨b,sb,?_⟩
  intro x y n C Y sx p pos hit
  have e := cap x y n 100000000 C Y sx p pos hit
  exact price (by decide) (by decide) (energyPos n y) e

#print axioms trillion
end TripleSearch.Universal
