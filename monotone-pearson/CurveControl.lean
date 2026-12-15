import ThreeBasis
namespace TripleSearch

namespace CurveControl

/-- Three control values of a quadratic moment, with integer
barycentric weights u,v and common weight u+v. -/
theorem bernstein (x y u v : Int) :
    (u*x+v*y)*(u*x+v*y) =
    u*u*(x*x)+2*(u*v)*(x*y)+v*v*(y*y) := by
  rw [Int.add_mul,Int.mul_add,Int.mul_add]
  rw [show u*x*(u*x)=u*u*(x*x) by ac_rfl,
      show u*x*(v*y)=u*v*(x*y) by ac_rfl,
      show v*y*(u*x)=u*v*(x*y) by ac_rfl,
      show v*y*(v*y)=v*v*(y*y) by ac_rfl]
  rw [Int.mul_assoc 2]
  omega

theorem linear (x y u v : Int) :
    (u+v)*(u*x+v*y) = u*u*x+u*v*(x+y)+v*v*y := by
  rw [Int.add_mul,Int.mul_add,Int.mul_add,Int.mul_add]
  simp only [Int.mul_assoc, Int.mul_left_comm v u]
  omega

theorem controls {a b c u v : Int} (x : 0≤a) (y : 0≤b) (z : 0≤c)
    (p : 0≤u) (q : 0≤v) : 0 ≤ u*u*a+2*(u*v)*b+v*v*c := by
  exact Int.add_nonneg (Int.add_nonneg
    (Int.mul_nonneg (Int.mul_nonneg p p) x)
    (Int.mul_nonneg (Int.mul_nonneg (by decide) (Int.mul_nonneg p q)) y))
    (Int.mul_nonneg (Int.mul_nonneg q q) z)

/-- The extreme slope moment of a bounded discrete primitive.
h is its range bound, a,b its endpoints, n the length less one.
Either sign of b-a gives a valid bound. -/
theorem momentPlus {n h a b t : Int} (hn : 0≤n) (ah : a≤h) (bh : b≤h)
    (ap : 0≤a) (bp : 0≤b) (p : n*(a+b)-2*(n*h) ≤ t)
    (q : t ≤ n*(a+b)) :
    - (n*(2*h-(b-a))) ≤ t ∧ t ≤ n*(2*h-(b-a)) := by
  have i := Int.mul_le_mul_of_nonneg_left ah hn
  have j := Int.mul_le_mul_of_nonneg_left bh hn
  have k := Int.mul_nonneg hn ap
  have l := Int.mul_nonneg hn bp
  rw [Int.mul_add] at p q
  simp only [Int.mul_sub,Int.mul_left_comm n 2]
  omega

/-- S and T denote absolute moments, n is length less one. This
is the mass bound after using sum |2j+1-length| ≤ length²/2. -/
theorem fittedMass {n h S T : Int} (hn : 0<n)
    (hs : 0≤S) (ht : 0≤T) (bd : T ≤ n*(2*h-S)) :
    2*n*(n+2)*S+3*(n+1)*T ≤ 2*n*(n+2)*(3*h) := by
  have step := Int.mul_le_mul_of_nonneg_left bd (show 0≤3*(n+2) by omega)
  have smaller := Int.mul_le_mul_of_nonneg_right (show 3*(n+1)≤3*(n+2) by omega) ht
  have pos := Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt hn)
    (show 0≤n+2 by omega)) hs
  rw [show 3*(n+2)*(n*(2*h-S))=3*(n*(n+2))*(2*h-S) by ac_rfl,
      Int.mul_sub,show 3*(n*(n+2))*(2*h)=2*n*(n+2)*(3*h) by ac_rfl,
      Int.mul_assoc 3 (n*(n+2)) S] at step
  rw [show 2*n*(n+2)*S = 2*(n*(n+2)*S) by ac_rfl]
  omega

#print axioms bernstein
#print axioms linear
#print axioms controls
#print axioms momentPlus
#print axioms fittedMass
end CurveControl
end TripleSearch
