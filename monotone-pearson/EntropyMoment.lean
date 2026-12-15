import EntropyDeficit
namespace TripleSearch.Universal
open BlockError Coherent CorrelationKernel MarginRaw PatternBound Trace

def excess (f x : Seq) : Seq := fun i => f i*f i-x i*x i
def partner (f x : Seq) : Seq := fun i => (f i+x i)*excess f x i
def gap (f x : Seq) : Seq := fun i => f i-x i
def sixth (f x : Seq) : Seq :=
  fun i => (f i*f i+x i*x i)*sq (excess f x) i

theorem pairing (f x : Seq) (n : Nat) :
    inner (gap f x) (partner f x) n = energy (excess f x) n := by
  apply congrSum;intro i _
  change (f i-x i)*((f i+x i)*excess f x i)=excess f x i*excess f x i
  rw [←Int.mul_assoc]
  have e : (f i-x i)*(f i+x i)=excess f x i := by
    rw [excess,Int.sub_mul,Int.mul_add,Int.mul_add,Int.mul_comm (x i) (f i)];omega
  rw [e]

theorem estimate (f x : Seq) (n : Nat) :
    energy (partner f x) n≤2*total n (sixth f x) := by
  rw [←PatternBound.left]
  apply mono;intro i _
  let a := f i
  let b := x i
  let z := excess f x i
  have e : (a+b)*(a+b)≤2*(a*a+b*b) := by
    have v := RampEnergy.sqn (a-b)
    simp only [Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,Int.mul_comm b a] at v ⊢
    omega
  have t := Int.mul_le_mul_of_nonneg_right e (RampEnergy.sqn z)
  rw [show (a+b)*(a+b)*(z*z)=(a+b)*z*((a+b)*z) by ac_rfl,Int.mul_assoc 2] at t
  exact t

/-- If the sixth and fourth moments have the sign-sum relation, a
small mean square prediction loss bounds the squared second-order error. -/
theorem concentrate (f x : Seq) (K : Int) (n : Nat)
    (mom : total n (sixth f x)≤6*(K*K)*energy (excess f x) n) :
    energy (excess f x) n≤12*(K*K)*energy (gap f x) n := by
  let a := energy (excess f x) n
  let b := energy (gap f x) n
  let c := 12*(K*K)
  have e : energy (partner f x) n≤c*a := by
    have := estimate f x n
    unfold c a
    rw [Int.mul_assoc 12,show (12:Int)=2*6 by decide,Int.mul_assoc]
    rw [Int.mul_assoc 6] at mom
    omega
  have t := cs (gap f x) (partner f x) n
  rw [pairing] at t
  have bp : 0≤b := energyPos _ _
  have v := Int.le_trans t (Int.mul_le_mul_of_nonneg_left e bp)
  change a*a≤b*(c*a) at v
  rw [show b*(c*a)=a*(c*b) by ac_rfl] at v
  change a≤c*b
  by_cases hp : 0<a
  · exact Int.le_of_mul_le_mul_left v hp
  exact Int.le_trans (by omega) (Int.mul_nonneg
    (Int.mul_nonneg (show (0:Int)≤12 by decide) (RampEnergy.sqn _)) bp)

#print axioms pairing
#print axioms estimate
#print axioms concentrate
end TripleSearch.Universal
