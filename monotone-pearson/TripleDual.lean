import TripleProjection
namespace TripleSearch

/-- The scaled quadratic is nonnegative for every nonnegative rational t/u.
Testing the minimizer when the linear term points down gives the gate. -/
theorem dualTest (A B C : Int) (a : 0<A)
    (h : ∀ t u : Int, 0≤t → 0<u →
      2*B*(t*u) ≤ A*(t*t)+C*(u*u)) :
    0≤C ∧ max 0 B*max 0 B ≤ A*C := by
  have c := h 0 1 (by decide) (by decide)
  simp only [Int.mul_zero,Int.zero_mul,Int.one_mul,Int.mul_one,Int.zero_add] at c
  refine ⟨c,?_⟩
  by_cases b : B≤0
  · rw [Int.max_eq_left b,Int.zero_mul]
    exact Int.mul_nonneg (by omega) c
  rw [Int.max_eq_right (by omega)]
  have v := h B A (by omega) a
  rw [show 2*B*(B*A)=2*(A*(B*B)) by ac_rfl,
    show C*(A*A)=A*(A*C) by ac_rfl] at v
  exact Int.le_of_mul_le_mul_left (show A*(B*B)≤A*(A*C) by omega) a

/-- Two cycles, multiplied by 70. U,V,T stand for 1,p,p². -/
def short (m : Moments) := 140*m.U - 140*m.V + 35*m.T
def pair (m : Moments) := 102*m.U + 24*m.V + 22*m.T

theorem equalAt (m : Moments) (rel : 13*m.T-164*m.V+38*m.U=0) :
    short m=pair m := by unfold short pair; omega

def rootPoly (p q : Int) := 13*(p*p)-164*(p*q)+38*(q*q)
theorem bracket :
    0<rootPoly 236126996 1000000000 ∧ rootPoly 236126997 1000000000<0 := by decide

/-- Slopes per piece for a short cycle and a two-piece cycle, times 70.
The optimal frequency cancels the first derivative. -/
theorem cancelSlope (p q : Int) :
    (24*q+44*p)*(-140*q+70*p)+(140*q-70*p)*(24*q+44*p)=0 := by
  rw [Int.mul_comm (140*q-70*p),←Int.mul_add,show -140*q+70*p+(140*q-70*p)=0 by omega]
  simp

#print axioms dualTest
#print axioms equalAt
#print axioms bracket
#print axioms cancelSlope
end TripleSearch
