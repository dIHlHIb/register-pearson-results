import MarginUpper
import BucketReconstruct
import BucketBudget

/-! The event mass assumptions used in all levels follow from the
    original segment counts, independently of impulse collisions. -/
namespace DyadicInput
open MarginRows CorrelationKernel MarginRaw BucketReconstruct BucketBudget

theorem row {x : Seq} {N r : Nat} (U : Nat) (shape : Segments x N r)
    (small : ∀ i, 2≤i → i<N → (d2 x i).natAbs≤2) :
    sumAbs (interior N (events x U))≤4*r := by
  let f := fun i => if 2≤i ∧ i<N then (d2 x i).natAbs else 0
  have eq (l : List Nat) :
      sumAbs (interior N ((l.map (fun i => (i,d2 x i))).filter (fun e => e.2!=0))) =
      (l.map f).sum := by
    unfold sumAbs interior
    induction l with
    | nil => rfl
    | cons i l ih =>
      simp only [List.map_cons,List.sum_cons,List.filter_cons]
      by_cases zero : d2 x i=0
      · simp [zero,ih,f] at *
        exact ih
      · rw [if_pos (show (d2 x i != 0)=true from bne_iff_ne.mpr zero),List.filter_cons]
        simp only [decide_eq_true_eq]
        by_cases inside : 2≤i ∧ i<N
        · rw [if_pos inside,List.map_cons,List.sum_cons,ih]
          simp [f,inside]
        · rw [if_neg inside,ih]
          simp [f,inside]
  obtain ⟨l,len,cover⟩ := shape.cover
  unfold events
  rw [eq]
  have b : ∀ i, f i≤2 := by
    intro i
    unfold f
    split
    · rename_i inside
      exact small _ inside.1 inside.2
    · omega
  have s : ∀ i, f i≠0 → i∈l := by
    intro i ne
    unfold f at ne
    split at ne
    · rename_i inside
      exact cover _ inside.1 inside.2 (by omega)
    · contradiction
  exact Nat.le_trans (charge _ 2 l f b s) (by omega)

theorem pair {x y : Seq} {W n r s G : Nat} {p q : Int}
    (h : Instance x y W n r s G p q) (U : Nat) :
    sumAbs (interior (n+W) (events x U))≤4*r ∧
    sumAbs (interior W (events (rev W y) U))≤4*s := by
  refine ⟨row U h.xcuts h.text.bounded,row U (reverseShape h.ycuts) ?_⟩
  intro i lo hi
  rw [reverseSecond i lo hi]
  exact h.template.bounded _ (by omega) (by omega)

#print axioms row
#print axioms pair
end DyadicInput
