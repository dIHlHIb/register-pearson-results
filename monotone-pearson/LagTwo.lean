import StepSweep
namespace TwoLag

open CorrelationKernel BlockError Coherent StepSweep

def mixed (x : Seq) (i : Nat) := x (i+3)-x (i+2)-x (i+1)+x i

theorem sparse (x : Seq) (i : Nat) :
    mixed x i = d2 x (i+3) + d2 x (i+2) := by
  simp only [d2,d,prev,mixed]; omega

theorem correlation (x y : Seq) (W : Nat) :
    mixed (dot x y W) = dot (mixed x) y W := by
  funext i
  simp only [mixed,dot,←Carrier.sub,←Carrier.add]
  apply congrSum; intro k _
  simp only [mixed,Int.sub_mul,Int.add_mul,Nat.add_right_comm i 3 k,
    Nat.add_right_comm i 2 k,Nat.add_right_comm i 1 k]

def lag (x : Seq) (i : Nat) := x (i+2)-x i
def affine (x : Seq) (n : Nat) (a b : Int) :=
  ∀ i, i<n → mixed x i=a+b*(i:Int)

variable {x : Seq} {n : Nat} {a b : Int}

theorem advance (h : affine x n a b) {m : Nat} (hm : m≤n) :
    2*(lag x m-lag x 0) = 2*a*m + b*(m:Int)*(m-1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have g := ih (by omega)
    have t : lag x (m+1)-lag x m = a+b*(m:Int) := by
      have := h m hm
      unfold lag mixed at *
      rw [show m+1+2=m+3 by omega]
      omega
    simp only [Int.natCast_succ,Int.mul_add,Int.mul_sub,Int.add_mul,Int.mul_one,
      Int.one_mul] at g ⊢
    omega

def rhs (a b d j e : Int) :=
  6*j*d+6*a*(j*(j-1+e))+b*(j*(j-1)*(4*j-5+6*e))

theorem step (a b d j e : Int) :
    rhs a b d (j+1) e - rhs a b d j e =
    6*d+6*a*(2*j+e)+3*b*((2*j+e)*(2*j+e-1))-3*b*(e*(e-1)) := by
  simp only [rhs,Int.mul_add,Int.add_mul,Int.sub_mul,Int.mul_sub,Int.one_mul,
    Int.mul_one,Int.mul_assoc,Int.mul_left_comm j (4:Int),Int.mul_left_comm j (6:Int),
    Int.mul_left_comm j (5:Int),Int.mul_left_comm j (2:Int),Int.mul_left_comm e (2:Int),
    Int.mul_left_comm e j,Int.mul_comm e j,Int.mul_comm j d,Int.mul_left_comm b (2:Int),
    Int.mul_left_comm a (2:Int),Int.mul_comm j (4:Int),Int.mul_comm j (5:Int),
    Int.mul_left_comm b (4:Int),Int.mul_left_comm b (6:Int),Int.mul_left_comm b (5:Int)]
  omega

#print axioms sparse
#print axioms correlation
#print axioms advance
#print axioms step
/-- Within a cell, the two parities are cubics. No extrapolation of
the affine hypothesis beyond its m tested residuals is needed. -/
theorem cell (h : affine x n a b) {j e : Nat} (p : e≤1) (r : 2*j+e≤n+2) :
    6*(x (2*j+e)-x e)=rhs a b (lag x 0) (j:Int) (e:Int) := by
  induction j with
  | zero => simp [rhs]
  | succ j ih =>
    have prev := ih (by omega)
    have t := advance h (m:=2*j+e) (by omega)
    have z : (e:Int)*((e:Int)-1)=0 := by
      rcases (show e=0 ∨ e=1 by omega) with h0|h0 <;> simp [h0]
    have f := step a b (lag x 0) (j:Int) (e:Int)
    rw [z,Int.mul_zero] at f
    rw [Int.natCast_add,Int.natCast_mul,show ((2:Nat):Int)=2 by rfl,
      Int.mul_assoc 2 a,Int.mul_assoc b] at t
    rw [show 2*j.succ+e=2*j+e+2 by omega,Int.natCast_succ]
    rw [Int.mul_assoc 6 a,Int.mul_assoc 3 b] at f
    unfold lag at *
    omega

#print axioms cell
end TwoLag
