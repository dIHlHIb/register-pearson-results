import TraceFinite
namespace TripleSearch.Trace
open BlockError Coherent CorrelationKernel

/-- The residual of a coarse box is placed in four disjoint subboxes.
The sample positions include the re-centering at each scale. -/
def scatter (h : Nat) (e : Curve) : Curve := fun t =>
  e (t-h)+e t+e (t+h)+e (t+h+h)

theorem fourBoxes (h : Nat) (e : Curve) (t : Int) :
    box h (scatter h e) t=box (h*4) e (t-h) := by
  rw [show h*4=h+h+h+h by omega,join,join,join,
    show t-(h:Int)+(h+h+h:Nat)=t+h+h by omega,
    show t-(h:Int)+(h+h:Nat)=t+h by omega,Int.sub_add_cancel]
  unfold box
  rw [←Carrier.add,←Carrier.add,←Carrier.add]
  apply congrSum
  intro i _
  unfold scatter
  rw [show t+(i:Int)-h=t-h+i by omega,show t+(i:Int)+h=t+h+i by omega,
      show t+h+(i:Int)+h=t+h+h+i by omega]

def pending (e : Nat → Curve) (t : Int) (j : Nat) :=
  box (4^j) (e j) (t-offset j)

def corrected (f e : Nat → Curve) (j : Nat) : Curve := fun t =>
  f j t - e j t + scatter (4^j) (e (j+1)) t

def responses (f : Nat → Curve) (t : Int) : Nat → Int
  | 0 => 0
  | j+1 => responses f t j+box (4^j) (f j) (t-offset j)

theorem feedback (f e : Nat → Curve) (t : Int) (j : Nat) :
    responses (corrected f e) t j=responses f t j+pending e t j-pending e t 0 := by
  induction j with
  | zero => simp [responses]
  | succ j ih =>
    have localEq : box (4^j) (corrected f e j) (t-offset j)=
        box (4^j) (f j) (t-offset j)-pending e t j+pending e t (j+1) := by
      simp only [corrected,box,Carrier.add,Carrier.sub]
      rw [←show box (4^j) (scatter (4^j) (e (j+1))) (t-offset j)=
        total (4^j) (fun i => scatter (4^j) (e (j+1)) (t-offset j+i)) from rfl,
        fourBoxes]
      simp only [pending,Nat.pow_succ,offset,Int.natCast_add,←Int.sub_sub,box]
    rw [responses,responses,ih,localEq];omega

theorem boundResidual (s : Int) (h : Nat) (e : Curve)
    (bound : ∀ t, -s≤2*e t ∧ 2*e t≤s) (t : Int) :
    -(2*s)≤scatter h e t ∧ scatter h e t≤2*s := by
  have := bound (t-h)
  have := bound t
  have := bound (t+h)
  have := bound (t+h+h)
  unfold scatter;omega

def nearest (v s : Int) := (2*v+s)/(2*s)

theorem digitBound (v s : Int) (pos : 0<s) (lo : -(10*s)≤v) (hi : v≤10*s) :
    let q := nearest v s
    let e := v-s*q
    (-10:Int)≤q ∧ q≤10 ∧ -s≤2*e ∧ 2*e≤s := by
  intro q e
  have z := Int.emod_add_ediv (2*v+s) (2*s)
  have l := Int.emod_nonneg (2*v+s) (show 2*s≠0 by omega)
  have g := Int.emod_lt_of_pos (2*v+s) (show 0<2*s by omega)
  rw [Int.mul_assoc] at z
  change (2*v+s)%(2*s)+2*(s*q)=2*v+s at z
  have h : -s≤2*e ∧ 2*e≤s := by unfold e;omega
  refine ⟨?_,?_,h⟩
  · apply Int.le_of_not_gt;intro a
    have t := Int.mul_le_mul_of_nonneg_left (show q≤ -11 by omega) (Int.le_of_lt pos)
    rw [Int.mul_neg,Int.mul_comm _ 11] at t
    unfold e at h;omega
  · apply Int.le_of_not_gt;intro a
    have t := Int.mul_le_mul_of_nonneg_left (show 11≤q by omega) (Int.le_of_lt pos)
    rw [Int.mul_comm _ 11] at t
    unfold e at h;omega

theorem boundedInput (s : Int) (h : Nat) (f e : Curve)
    (own : ∀ t, -(8*s)≤f t ∧ f t≤8*s)
    (prev : ∀ t, -s≤2*e t ∧ 2*e t≤s) (t : Int) :
    -(10*s)≤f t+scatter h e t ∧ f t+scatter h e t≤10*s := by
  have := own t
  have := boundResidual s h e prev t
  omega

#print axioms fourBoxes
#print axioms feedback
#print axioms boundResidual
#print axioms digitBound
#print axioms boundedInput
end TripleSearch.Trace
