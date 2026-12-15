import WordDual
namespace TripleSearch

namespace PriceRefine

/- Common positive denominators are cleared. In cross inequalities x,y are
the two slopes multiplied by cell width, not the endpoint positions. -/
variable {l r u v x y e d : Int}

theorem crossIdentity (l r u v x y : Int) :
    (u+x-r)+(v-y-l) = (u-l)+(v-r)+(x-y) := by omega

theorem splitDrop (a : u-l ≤ d) (b : v-r ≤ d)
    (h : e < (u+x-r)+(v-y-l)) : e-2*d < x-y := by omega

theorem rise (a : u-l ≤ d) (b : v-r ≤ d)
    (h : r ≤ u+x) (k : l ≤ v-y) : y-x ≤ 2*d := by omega

theorem stop (h : (u+x-r)+(v-y-l) ≤ e) (a : r ≤ u+x) (b : l ≤ v-y) :
    u+x-r ≤ e ∧ v-y-l ≤ e := by omega

/-- Transfer either endpoint bound across an entire chord. -/
theorem interpolate (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (p : u-l ≤ e) (q : v-r ≤ e) :
    a*u+b*v-(a*l+b*r) ≤ (a+b)*e := by
  have g := Int.mul_le_mul_of_nonneg_left p ha
  have h := Int.mul_le_mul_of_nonneg_left q hb
  rw [Int.mul_sub] at g h
  rw [Int.add_mul]
  omega

/-- Scaled slope drops at the split cells of one depth. -/
theorem telescope (X Y : Nat → Int) (n : Nat)
    (drop : ∀ i, i ≤ n → e-2*d < X i-Y i)
    (back : ∀ i, i < n → X (i+1)-Y i ≤ 2*d) :
    ((n:Int)+1)*(e-4*d)+2*d < X 0-Y n := by
  induction n with
  | zero =>
    have h := drop 0 (Nat.le_refl _)
    simp only [Int.natCast_zero, Int.zero_add, Int.one_mul]
    omega
  | succ n ih =>
    have h := ih (fun i hi => drop i (by omega)) (fun i hi => back i (by omega))
    have u := drop (n+1) (by omega)
    have v := back n (by omega)
    rw [Int.natCast_succ, Int.add_mul, Int.one_mul]
    omega

theorem levelBound (X Y : Nat → Int) (n : Nat) (cap : Int)
    (drop : ∀ i, i ≤ n → e-2*d < X i-Y i)
    (back : ∀ i, i < n → X (i+1)-Y i ≤ 2*d)
    (h : X 0 ≤ cap) (k : 0 ≤ Y n) (hd : 0 ≤ d) (hd' : 8*d ≤ e) :
    ((n:Int)+1)*e < 2*cap := by
  have p := telescope X Y n drop back
  have q := Int.mul_le_mul_of_nonneg_left (show e ≤ (e-4*d)+(e-4*d) by omega)
    (show 0 ≤ (n:Int)+1 by omega)
  rw [Int.mul_add] at q
  omega

/-- Interior lower bound, endpoints upper bounds. A strict chord
violation rules out any common majorant with endpoint accuracy e. -/
theorem incompatible {a b middle A B M : Int}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (fail : a*u+b*v < (a+b)*(middle-e))
    (aff : (a+b)*M = a*A+b*B) (above : middle ≤ M)
    (fits : A ≤ u+e) : v+e < B := by
  apply Classical.byContradiction
  intro h
  have p := interpolate (l:=u) (r:=v) a b ha hb
    (show A-u ≤ e by omega) (show B-v ≤ e by omega)
  have q := Int.mul_le_mul_of_nonneg_left above (Int.add_nonneg ha hb)
  rw [Int.mul_sub] at fail
  omega

/-- The midpoint obstruction with the curvature-times-distance-squared
term already in the common units of the values. -/
theorem midpoint {m A B M curvature : Int}
    (gap : 4*(l+r)+curvature ≤ 8*m)
    (major : m ≤ M) (aff : 2*M = A+B)
    (p : A ≤ l+e) (q : B ≤ r+e) : curvature ≤ 8*e := by omega

#print axioms crossIdentity
#print axioms splitDrop
#print axioms rise
#print axioms stop
#print axioms interpolate
#print axioms telescope
#print axioms levelBound
#print axioms incompatible
#print axioms midpoint
end PriceRefine
end TripleSearch
