import JointChain
namespace TripleSearch.Joint
open BlockError Coherent CorrelationKernel MarginRaw PatternBound Trace

/-- One sharp central contribution and geometric tails on either side. -/
theorem linear {b R : Int} (bp : 2≤b) (rp : 0<R) (xs : List Band)
    (ok : ∀ r ∈ xs, Valid (R*R) r) (sorted : xs.Pairwise (Apart b))
    (q : Int) (credit : q≤4*R) (cap : ∀ r ∈ xs, q≤b*r.u) :
    b*mass xs+q≤(b+8)*R := by
  have b0 : 0<b := by omega
  have bR := Int.mul_nonneg (Int.le_of_lt b0) (Int.le_of_lt rp)
  induction xs generalizing q with
  | nil => simp only [mass,List.map_nil,List.sum_nil,Int.mul_zero,Int.add_mul];omega
  | cons r xs ih =>
    obtain ⟨h,g⟩ := List.pairwise_cons.mp sorted
    have more : ∀ y ∈ xs, Valid (R*R) y := fun y hy => ok y (by simp [hy])
    obtain ⟨xp,xx,xu,xv,uv⟩ := ok r (by simp)
    have qu := cap r (by simp)
    change b*(r.x+mass xs)+q≤_
    rw [Int.mul_add,Int.add_mul]
    by_cases main : 2*R≤b*r.u
    · have t : ∀ y ∈ xs, y.v≤2*R/b := by
        intro y hy
        obtain ⟨yp,_,_,yv,_⟩ := more y hy
        have c := crossing bp rp uv main (show 0≤y.v by omega) (h y hy).2
        rw [Int.mul_comm b] at c
        exact (Int.le_ediv_iff_mul_le b0).2 c
      have s := decay bp xs more g (2*R/b) (Int.ediv_nonneg (by omega) (by omega)) t
      have tv := Int.mul_le_mul_of_nonneg_left s (Int.le_of_lt b0)
      rw [Int.mul_left_comm b 2,Int.mul_comm b (2*R/b)] at tv
      have bound : 2*R/b*b≤2*R := (Int.le_ediv_iff_mul_le b0).1 (Int.le_refl _)
      have := Int.mul_le_mul_of_nonneg_left (squareBound (Int.le_of_lt rp) xx) (Int.le_of_lt b0)
      omega
    have x := Int.mul_le_mul_of_nonneg_left xu (Int.le_of_lt b0)
    have p : ∀ y ∈ xs, 2*(b*r.u)≤b*y.u := by
      intro y hy
      have v := Int.le_trans
        (Int.mul_le_mul_of_nonneg_right (lead bp) (show 0≤r.u by omega)) (h y hy).1
      rw [Int.mul_left_comm 2]
      apply Int.mul_le_mul_of_nonneg_left _ (Int.le_of_lt b0)
      omega
    have z := ih more g (2*(b*r.u)) (by omega) p
    rw [Int.add_mul] at z;omega

#print axioms linear
end TripleSearch.Joint
