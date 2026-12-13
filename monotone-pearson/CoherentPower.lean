import CoherentMass
import RampEnergy
namespace Coherent
open BlockError CorrelationKernel Pulses MarginRaw

def A (b j : Nat) : Int := 2^(j/b)
def sq (f : Seq) : Seq := fun j => f j*f j

theorem ones (n : Nat) (f : Seq) (ones : ∀ k, k<n → f k=1) :
    total n f=(n:Int) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total,ih (fun k h => ones k (by omega)),ones n (by omega)]; omega

theorem flat {b n : Nat} (h : n≤b) : total n (sq (A b))=(n:Int) := by
  apply ones
  intro k hk
  simp [sq,A,Nat.div_eq_of_lt (show k<b by omega)]

theorem twice {b : Nat} (bp : 0<b) (j : Nat) : A b (b+j)=2*A b j := by
  unfold A
  rw [Nat.add_comm b j,Nat.add_div_right _ bp,Int.pow_succ,Int.mul_comm]

theorem repeatSum {b : Nat} (bp : 0<b) (n : Nat) :
    total (b+n) (sq (A b))=b+(4:Int)*total n (sq (A b)) := by
  induction n with
  | zero => simp [total,flat (Nat.le_refl b)]
  | succ n ih =>
    have f : sq (A b) (b+n)=4*sq (A b) n := by
      unfold sq
      rw [twice bp,show (4:Int)=2*2 by decide]; ac_rfl
    rw [Nat.add_succ,total.eq_2 _ (b+n),total.eq_2 _ n,ih,f]; omega

theorem series {b : Nat} (bp : 0<b) (j : Nat) :
    let z := (b:Int)*sq (A b) j
    let e := total (j+1) (sq (A b))
    z≤4*e+b ∧ e+b≤2*z ∧ (b≤j → z≤4*e) := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    dsimp only
    by_cases lt : j<b
    · rw [flat lt,show sq (A b) j=1 by simp [sq,A,Nat.div_eq_of_lt lt],Int.mul_one]
      omega
    let k := j-b
    have r := ih k (by unfold k; omega)
    have f : (b:Int)*sq (A b) (b+k)=4*(b*sq (A b) k) := by
      unfold sq
      rw [twice bp,show (4:Int)=2*2 by decide]; ac_rfl
    have e := repeatSum bp (k+1)
    rw [←Nat.add_assoc,show b+k=j by unfold k; omega] at e
    rw [show b+k=j by unfold k; omega] at f
    dsimp only at r
    omega

theorem shifted {q : Nat} (qp : 0<q) (b j : Nat) :
    total (j+q) (sq (heights q b))=((q-1:Nat):Int)+total (j+1) (sq (A b)) := by
  rw [show j+q=q-1+(j+1) by omega,splitSum,ones (q-1) _ (by
    intro i hi; simp [sq,heights,show i+1-q=0 by omega])]
  apply congrArg (Int.add _)
  apply congrSum
  intro i _
  simp [sq,heights,A,show q-1+i+1-q=i by omega]

def raw (q b j : Nat) := ((b-1-j:Nat):Int)+total (j+q) (sq (heights q b))

theorem rawBounds {q b : Nat} (qp : 0<q) (fit : q≤b) (j : Nat) :
    let z := (b:Int)*sq (A b) j
    z≤4*raw q b j ∧ raw q b j≤3*z ∧ (j<b → raw q b j=(q:Int)+b-1) := by
  have h := series (show 0<b by omega) j
  have p : (0:Int)<A b j := (growth (j/b)).1
  have f : (1:Int)≤sq (A b) j := by
    exact Int.mul_le_mul (show (1:Int)≤A b j from p) (show (1:Int)≤A b j from p)
      (by decide) (by omega)
  have w := Int.mul_le_mul_of_nonneg_left f (show (0:Int)≤b by omega)
  rw [Int.mul_one] at w
  dsimp only at h ⊢
  unfold raw
  rw [shifted qp]
  by_cases lt : j<b
  · rw [flat lt,show sq (A b) j=1 by simp [sq,A,Nat.div_eq_of_lt lt],Int.mul_one]
    omega
  omega

theorem loss (n : Nat) (x : Seq) (a : Int) :
    2*(a*total n x)≤total n (sq x)+(n:Int)*(a*a) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have h := RampEnergy.sqn (a-x n)
    simp only [Int.sub_mul,Int.mul_sub,Int.mul_comm (x n) a] at h
    rw [total,total,Int.natCast_succ,Int.add_mul,Int.one_mul,
      Int.mul_add a,show sq x n=x n*x n by rfl]
    omega

theorem cauchy (n : Nat) (x : Seq) :
    total n x*total n x≤(n:Int)*total n (sq x) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have w := loss n x (x n)
    rw [total,total,Int.natCast_succ,show sq x n=x n*x n by rfl]
    simp only [Int.add_mul,Int.mul_add,Int.one_mul,Int.mul_comm (total n x) (x n)]
    omega

theorem padded (n a : Nat) (x : Seq) :
    ((a:Int)+total n x)*((a:Int)+total n x) ≤ ((a:Int)+n)*((a:Int)+total n (sq x)) := by
  have h := loss n x 1
  simp only [Int.one_mul,Int.mul_one] at h
  have m := Int.mul_le_mul_of_nonneg_left h (show (0:Int)≤a by omega)
  rw [Int.mul_left_comm _ 2,Int.mul_add] at m
  have c := cauchy n x
  simp only [Int.add_mul,Int.mul_add,Int.mul_comm (total n x) (a:Int),Int.mul_comm (n:Int) (a:Int)]
  omega
#print axioms series
#print axioms rawBounds
#print axioms padded
end Coherent
