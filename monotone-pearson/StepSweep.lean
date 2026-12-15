import CarrierBlock
/-! Exact events and the integer quadratic cut for step data. -/
namespace StepSweep
open CorrelationKernel BlockError Coherent

def dot (x y : Seq) (W i : Nat) := total W (fun k => x (i+k)*y k)
def edge (x : Seq) (i : Nat) := x (i+1)-x i
def endZero (y : Seq) (W : Nat) : Seq := fun k => if k<W then y k else 0

theorem slope (x y : Seq) (W i : Nat) :
    dot x y W (i+1)-dot x y W i=total W (fun k => edge x (i+k)*y k) := by
  unfold dot
  rw [←Carrier.sub]
  exact congrSum _ _ _ (fun k _ => by rw [edge,Int.sub_mul,Nat.add_right_comm i 1 k])

theorem event (x y : Seq) (W i : Nat) :
    dot x y W (i+2)-dot x y W (i+1)-(dot x y W (i+1)-dot x y W i) =
      -total (W+1) (fun k => edge x (i+k)*d (endZero y W) k) := by
  rw [slope x y W (i+1),slope]
  simp only [d,Int.mul_sub]
  rw [Carrier.sub]
  have now : total (W+1) (fun k => edge x (i+k)*endZero y W k)=
      total W (fun k => edge x (i+k)*y k) := by
    rw [total.eq_2,show endZero y W W=0 by simp [endZero],Int.mul_zero,Int.add_zero]
    exact congrSum _ _ _ (fun k h => by rw [endZero,if_pos h])
  have before : total (W+1) (fun k => edge x (i+k)*prev (endZero y W) k)=
      total W (fun k => edge x (i+1+k)*y k) := by
    rw [Nat.add_comm W 1,splitSum 1 W,total,total,prev,Int.mul_zero,Int.zero_add,Int.zero_add]
    apply congrSum
    intro k h
    rw [Nat.add_comm 1 k,prev,endZero,if_pos h,←Nat.add_assoc,Nat.add_right_comm i k 1]
  rw [now,before]
  omega

theorem linear {f : Seq} (i n : Nat)
    (quiet : ∀ k, k<n → edge f (i+k+1)=edge f (i+k)) :
    f (i+n)=f i+(n:Int)*edge f i ∧ edge f (i+n)=edge f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := ih (fun k h => quiet k (by omega))
    rw [←Nat.add_assoc,quiet _ (by omega),Int.natCast_succ,Int.add_mul,Int.one_mul]
    have h : f (i+n+1)-f (i+n)=edge f i := this.2
    omega

theorem polynomial (q z c s v h e i : Int) :
    q*((c+i*s)*(c+i*s))-z*(v+i*h-i*e*(i*e)) =
      (q*(s*s)+z*(e*e))*(i*i)+(2*q*c*s-z*h)*i+(q*(c*c)-z*v) := by
  have prod : (c+i*s)*(c+i*s)=c*c+2*c*s*i+s*s*(i*i) := by
    rw [Int.add_mul,Int.mul_add,Int.mul_add,show c*(i*s)=c*s*i by ac_rfl,
      show i*s*c=c*s*i by ac_rfl,show i*s*(i*s)=s*s*(i*i) by ac_rfl,
      show 2*c*s*i=2*(c*s*i) by ac_rfl]
    omega
  rw [prod,Int.mul_sub,Int.mul_add z,Int.mul_add q,Int.mul_add q,
    Int.add_mul,Int.sub_mul,show q*(2*c*s*i)=2*q*c*s*i by ac_rfl,
    show q*(s*s*(i*i))=q*(s*s)*(i*i) by ac_rfl,
    show z*(i*h)=z*h*i by ac_rfl,show z*(i*e*(i*e))=z*(e*e)*(i*i) by ac_rfl]
  omega

theorem discriminant (a b c i : Int) (pos : 0<a) :
    a*(i*i)+b*i+c≤0 ↔ (2*a*i+b)*(2*a*i+b)≤b*b-4*a*c := by
  have form : (2*a*i+b)*(2*a*i+b)-(b*b-4*a*c)=4*a*(a*(i*i)+b*i+c) := by
    rw [Int.add_mul,Int.mul_add,Int.mul_add,Int.mul_add (4*a),Int.mul_add (4*a),
      show 2*a*i*(2*a*i)=(2*2)*a*(a*(i*i)) by ac_rfl,
      show 2*a*i*b=2*(a*(b*i)) by ac_rfl,
      show b*(2*a*i)=2*(a*(b*i)) by ac_rfl,Int.mul_assoc 4 a (b*i),
      show (2:Int)*2=4 by decide]
    omega
  constructor
  · intro h
    have := Int.mul_nonpos_of_nonneg_of_nonpos (by omega : 0≤4*a) h
    omega
  intro h
  apply Int.le_of_not_gt
  intro t
  have := Int.mul_pos (by omega : 0<4*a) t
  omega

/-- For a strictly negative threshold, a nonpositive covariance is
    rejected at equality. The degenerate case has C = X = 0. -/
theorem negativeGate (C X z q2 : Int) (var : 0≤X) (flat : X=0 → C=0) :
    (0<X ∧ (0<C ∨ q2*C*C<z*X)) ↔ ¬ (0<1-C ∧ 0<q2*C*C-z*X+1) := by
  by_cases h : X=0
  · simp [flat h,h]
  omega

#print axioms negativeGate
#print axioms event
#print axioms linear
#print axioms polynomial
#print axioms discriminant
end StepSweep
