import DyadicMean
import DyadicOdds
import DyadicRetry

/-! From the concrete odd-residue sampling law to the fraction of
    rejected seeds at a single live cell. The denominator is allowed
    to be one, in which case the carry slot is unused. -/
namespace DyadicCoin
open DyadicRoutes DyadicOdds DyadicHash DyadicMean BucketTail BucketBudget
variable {D M : Nat}

private theorem filterLe (l : List Nat) (f g : Nat → Bool)
    (sub : ∀ a, f a=true → g a=true) : (l.filter f).length≤(l.filter g).length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    rw [List.filter_cons,List.filter_cons]
    split
    · rename_i keep
      rw [if_pos (sub a keep),List.length_cons,List.length_cons]
      omega
    · split
      · rw [List.length_cons]; omega
      · exact ih

theorem collisions (dp : ∃ d : Nat, D=2^d) (mp : ∃ m : Nat, M=2^m) (big : 2≤M) :
    DyadicMean.collisions (odds (M*D)) D M := by
  intro i j t pair aim off
  refine Nat.le_trans (Nat.mul_le_mul_left M (filterLe _ _ _ ?_))
    (probability dp mp big off (by omega))
  intro a hit
  simp only [hashed,decide_eq_true_eq] at hit
  apply decide_eq_true
  exact hit.imp_right And.right

/-- A successful seed is a deterministic certificate. Once the table
    is sufficiently wide, at least two thirds of all seeds will work. -/
theorem third {W G B h j k r s δ : Nat} (xs ys : List Event)
    (dp : ∃ d : Nat, D=2^d) (mp : ∃ m : Nat, M=2^m)
    (wp : 0<W) (bp : 0<B) (slots : 16384*B≤M) (target : 16*(r+s)^2*G≤B^4)
    (width : (2*h)*2^j*B≤2*W) (prior : 4*64*G*(2*h)^3*2^j*δ≤W^3)
    (size : ∀ x∈xs, ∀ y∈ys, x.1/(2*h)+y.1/(2*h)<M*D)
    (aim : k/(2*h)<M*D)
    (left : sumAbs xs ≤ 4*r) (right : sumAbs ys ≤ 4*s) :
    3*DyadicRetry.failures W G (2*h) j δ ((odds (M*D)).map (noise h k D M xs ys)) ≤
    (odds (M*D)).length := by
  have budget := mean _ xs ys (collisions dp mp (by omega)) size aim left right
  have bound := DyadicRetry.third (noise:=(odds (M*D)).map (noise h k D M xs ys))
    wp bp slots target width prior (by rwa [List.length_map])
  rwa [List.length_map] at bound

#print axioms collisions
#print axioms third
end DyadicCoin
