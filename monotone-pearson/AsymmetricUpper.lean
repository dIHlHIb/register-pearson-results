import PatternPieces
import CarrierNegative
namespace PatternBound
open Coherent CorrelationKernel MarginRaw BlockError Carrier PieceSigns
variable {V F L a b c d p q G : Int} {W n i j k : Nat} {x y : Seq}


variable {s : Nat}

/-- Text length W+n. Only the template has a structural hypothesis.
Here k is the binary logarithmic norm budget H-1. -/
theorem positive (gp : 0<G) (pp : 0≤p) (qp : 0<q) (pq : p≤q)
    (wp : 0<W) (len : n≤W) (lp : 0<L) (yp : 0<cov W y y) (template : Parts y W s)
    (bound : ∀ i, i≤n → L≤varAt W x i ∧ varAt W x i≤4^k*L)
    (gap : ∀ i, i≤n → MarginGap.Gap G p q (energy x y W i) (6*prodAt W x y i) ∨
      prodAt W x y i≤0) :
    (outputs x y W n p q:Int)≤((k:Int)+1)*(2*(rate (16*s) G+1))+1 :=
  finiteProfile gp pp qp pq wp len lp yp bound gap (by omega) (template.bound wp)

theorem ordered.negate (h : ordered x n) : ordered (invert x) n := by
  rcases h with h|h
  · right; intro i hi; exact Int.neg_le_neg (h i hi)
  left; intro i hi; exact Int.neg_le_neg (h i hi)

theorem Parts.negate (h : Parts x W s) : Parts (invert x) W s := by
  induction h with
  | single _ _ p => exact .single _ _ p.negate
  | join p _ ih => exact .join p.negate ih

private theorem complementRuns {a b : Nat → Bool} (flip : ∀ i, i≤n → b i=(!a i)) :
    runs n b≤runs n a+1 := by
  have eq : switches n b=switches n a := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [switches,switches,ih (fun i h => flip i (by omega)),flip n (by omega),flip _ (by omega)]
      cases a n <;> cases a (n+1) <;> rfl
  have u := runCount n a
  have v := runCount n b
  split at u <;> split at u <;> split at v <;> split at v <;> omega

theorem below (gp : 0<G) (pp : 0<p) (qp : 0<q) (pq : p≤q)
    (wp : 0<W) (len : n≤W) (lp : 0<L) (yp : 0<cov W y y) (template : Parts y W s)
    (bound : ∀ i, i≤n → L≤varAt W x i ∧ varAt W x i≤4^k*L)
    (gap : ∀ i, i≤n → MarginGap.Gap G p q (energy x y W i) (-(6*prodAt W x y i)) ∨
      0≤prodAt W x y i) :
    (runs n (negative x y W p q):Int)≤((k:Int)+1)*(2*(rate (16*s) G+1))+2 := by
  have same (i) : energy x (invert y) W i=energy x y W i := by rw [energy,energy,sameNorm]
  have neg (i) : prodAt W x (invert y) i= -prodAt W x y i := negCov _ _ _
  have e := positive gp (Int.le_of_lt pp) qp pq wp len lp
    (show 0<cov W (invert y) (invert y) by rwa [sameNorm]) template.negate bound
    (by
      intro i hi
      rw [same,neg,Int.mul_neg]
      rcases gap i hi with g|g
      · exact .inl g
      exact .inr (by omega))
  have m : runs n (negative x y W p q)≤runs n (accepted x (invert y) W p q)+1 := by
    apply complementRuns
    intro i hi
    rw [negative,accepted,same,negCov,Int.mul_neg]
    rcases gap i hi with g|g
    · have h := MarginGap.flip gp (Int.le_of_lt pp) qp
        (Int.mul_pos (Int.lt_of_lt_of_le lp (bound i hi).1) yp) g
      rw [Int.neg_neg] at h
      exact h
    change MarginGap.belowZero p q (energy x y W i) (6*prodAt W x y i)=
      (!MarginGap.test p q (energy x y W i) (-(6*prodAt W x y i)))
    simp [MarginGap.belowZero,MarginGap.test,show 0≤6*prodAt W x y i by omega,
      show ¬0< -(6*prodAt W x y i) by omega]
  unfold outputs at e
  omega

#print axioms positive
#print axioms below

end PatternBound
