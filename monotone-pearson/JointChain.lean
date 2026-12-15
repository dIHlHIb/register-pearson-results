import EntropyMoment
namespace TripleSearch.Joint
open BlockError Coherent CorrelationKernel MarginRaw PatternBound Trace

structure Band where
  x : Int
  u : Int
  v : Int

def Valid (F : Int) (a : Band) :=
  0≤a.x ∧ a.x*a.x≤F ∧ a.x≤a.u ∧ a.x≤a.v ∧ a.u*a.v≤4*F

def Apart (b : Int) (a c : Band) :=
  (b*b)*a.u≤c.u ∧ (b*b)*c.v≤a.v

def mass (xs : List Band) := (xs.map Band.x).sum

theorem lead {b : Int} (bp : 2≤b) : 4≤b*b := by
  have := Int.mul_nonneg (show 0≤b-2 by omega) (show 0≤b-2 by omega)
  rw [Int.sub_mul,Int.mul_sub,Int.mul_sub,Int.mul_comm b 2] at this; omega

theorem decay {b F : Int} (bp : 2≤b) (xs : List Band)
    (ok : ∀ r ∈ xs, Valid F r)
    (sorted : xs.Pairwise (Apart b))
    (limit : Int) (lp : 0≤limit) (small : ∀ r ∈ xs, r.v≤limit) :
    mass xs≤2*limit := by
  induction xs generalizing limit with
  | nil => simp [mass];omega
  | cons r xs ih =>
    obtain ⟨h,g⟩ := List.pairwise_cons.mp sorted
    have t := ok r (by simp)
    have rr := small r (by simp)
    obtain ⟨xp,_,_,xv,_⟩ := t
    have le : ∀ y ∈ xs, y.v≤r.v/2 := by
      intro y hy
      have v := ok y (by simp [hy])
      obtain ⟨yp,_,_,yv,_⟩ := v
      have e := Int.mul_le_mul_of_nonneg_right (lead bp) (show 0≤y.v by omega)
      have := (h y hy).2
      omega
    have q := ih (fun y hy => ok y (by simp [hy])) g (r.v/2) (by omega) le
    change r.x+mass xs≤_
    omega

theorem crossing {b R u v : Int} (bp : 2≤b) (rp : 0<R)
    (small : u*v≤4*(R*R)) (big : 2*R≤b*u)
    {y : Int} (yp : 0≤y) (next : (b*b)*y≤v) :
    b*y≤2*R := by
  have up : 0≤u := by
    by_cases e : 0≤u
    · exact e
    have := Int.mul_nonneg (show 0≤b by omega) (show 0≤-u by omega)
    rw [Int.mul_neg] at this;omega
  have s := Int.mul_le_mul_of_nonneg_left next up
  have z := Int.mul_le_mul_of_nonneg_right big (Int.mul_nonneg (show 0≤b by omega) yp)
  rw [show b*u*(b*y)=u*(b*b*y) by ac_rfl] at z
  have t := Int.le_trans (Int.le_trans z s) small
  rw [show 4*(R*R)=(2*R)*(2*R) by rw [show (4:Int)=2*2 by decide];ac_rfl] at t
  exact Int.le_of_mul_le_mul_left t (by omega)

#print axioms decay
#print axioms crossing
end TripleSearch.Joint
