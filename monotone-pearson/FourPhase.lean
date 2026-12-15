import PhaseAverage
namespace TripleSearch

namespace FourPhase

/-- Signed column moments of the two priced walks. Hit weights
are b,c,g and absolute miss weights are a,d,e. -/
theorem moments (a b c d e g K : Int) (hp : b+c+g=K) (hn : a+d+e=K) :
    let u := 4*(a+g)+c+d
    (-2*a-2*b-2*c-2*d-2*e-2*g = -4*K) ∧
    (-4*a-c-d-4*g= -u) ∧ (-4*b-3*c-3*d-4*e= -(8*K-u)) ∧
    (-2*a+2*b+c-d-2*e+2*g = d-c) ∧
    (-2*a+2*b+3*c-3*d-2*e+2*g = c-d) := by
  dsimp; omega

theorem contrast (a k : Int) (lo : k≤a) (hi : 2*a≤3*k) (pos : 0<k) :
    let b := 4*k-2*a
    let c := 2*a-2*k
    let e := 3*k-2*a
    0≤b ∧ 0≤c ∧ 0≤e ∧ b+c=2*k ∧ k+c+e=2*k ∧ 4*k+c+c=4*a := by
  dsimp; omega

theorem delta (x y : Int) :
    (x+y)*(x+y)-x*x = 2*(x*y)+y*y ∧
    (x-y)*(x-y)-x*x = y*y-2*(x*y) := by
  simp only [Int.sub_mul,Int.mul_sub,Int.add_mul,Int.mul_add,Int.mul_comm y x]
  omega

/-- Clearing the derivative weights of the mixtures of the (3,4)
and (3,6) walks leaves one square for every contrast perturbation. -/
theorem support (k a y : Int) :
    (8*k-2*a)*((a+y)*(a+y)-a*a) +
    2*a*((4*k-a-y)*(4*k-a-y)-(4*k-a)*(4*k-a))=8*(k*(y*y)) := by
  rw [(delta a y).1,(delta (4*k-a) y).2,Int.mul_add,Int.mul_sub (2*a)]
  have h : (8*k-2*a)*(2*(a*y))=2*a*(2*((4*k-a)*y)) := by
    rw [show 8*k-2*a=2*(4*k-a) by omega]
    ac_rfl
  rw [h, Int.sub_mul (8*k) (2*a) (y*y),Int.mul_assoc 8]
  omega

/-- At x=107/56 take mass 5/14 on the first walk and 9/14 on
the second. The gap in doubled units is at least 1/44520. -/
theorem strictMiddle (u k : Int) :
    53*(210*(u*u)+108*((4*k-u)*(4*k-u))-1141*(k*k))=
    6*((53*u-72*k)*(53*u-72*k))+7*(k*k) := by
  simp only [Int.mul_sub,Int.sub_mul,Int.mul_add,Int.add_mul,Int.mul_assoc,
    Int.mul_left_comm u 72,Int.mul_left_comm u 4,Int.mul_left_comm k 53,
    Int.mul_left_comm k 72,Int.mul_left_comm k 4,Int.mul_left_comm u 53,Int.mul_comm k u]
  omega

theorem strictLow (a k : Int) :
    27*(19*(k*k+a*a)+2*((k-2*a)*(k-2*a))-20*(k*k))=
    (27*a-4*k)*(27*a-4*k)+11*(k*k) := by
  simp only [Int.mul_sub,Int.sub_mul,Int.mul_add,Int.add_mul,Int.mul_assoc,
    Int.mul_left_comm a 4,Int.mul_left_comm k 4,Int.mul_left_comm a 27,
    Int.mul_left_comm k 27,Int.mul_left_comm k 2,Int.mul_left_comm a 2,Int.mul_comm k a]
  omega

/-- The full interval of moment pairs is in a rational triangle.
Here X,Y have a common positive denominator D. -/
theorem controls (X Y D : Int) (h₁ : 36*Y+48*X≥131*D)
    (h₂ : Y≥8*X-9*D) (h₃ : 500*Y≤917*D) :
    let a := 21*(917*D-500*Y)
    let b := 1500*(Y-8*X+9*D)
    let c := 250*(36*Y+48*X-131*D)
    0≤a ∧ 0≤b ∧ 0≤c ∧ a+b+c=7*D ∧
    16250*a+16244*b+16251*c=84000*X ∧
    2750*a+2751*b+2751*c=10500*Y := by dsimp; omega

#print axioms moments
#print axioms contrast
#print axioms delta
#print axioms support
#print axioms strictMiddle
#print axioms strictLow
#print axioms controls
end FourPhase
end TripleSearch
