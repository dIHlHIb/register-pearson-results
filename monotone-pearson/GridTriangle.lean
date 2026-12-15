import PrefixSearch
import BinaryYoung
import BoxCertificate

namespace GridSearch
open Coherent CorrelationKernel MarginRaw BlockError Carrier PieceSigns PatternBound PatternBound.Bounded
variable {x y u v a b : Seq} {n i j k w h t e : Nat}

def hold (h : Nat) (x : Seq) : Seq := fun i => x (i/h)
def interp (h q t : Nat) (z : Seq) :=
  ((t+1:Nat):Int)*z q+((h-(t+1):Nat):Int)*prev z q

theorem uniform (n : Nat) (c : Int) (x : Seq) (same : ∀ i, i<n → x i=c) :
    total n x=(n:Int)*c := by
  rw [congrSum _ x (fun _ => c) same,Carrier.flat]

/-- Two input arrays held for h samples give triangular interpolation
of their ordinary convolution. Index zero is the first actual sample. -/
theorem triangle (h t : Nat) (short : t<h) (x y : Seq) (q : Nat) :
    conv (hold h x) (hold h y) (h*q+t) = interp h q t (conv x y) := by
  have hp : 0<h := by omega
  let u := t+1
  let v := h-(t+1)
  induction q generalizing x with
  | zero =>
    rw [Nat.mul_zero,Nat.zero_add,asSum,interp,prev,Int.mul_zero,Int.add_zero,conv]
    apply uniform
    intro i hi
    simp [hold,Nat.div_eq_of_lt (show i<h by omega),Nat.div_eq_of_lt (show t-i<h by omega)]
  | succ q ih =>
    let N := h*(q+1)+t
    let f := fun i => hold h x i * hold h y (N-i)
    have p : total u f=(u:Int)*(x 0*y (q+1)) := by
      apply uniform
      intro i hi
      have l : i≤t := by unfold u at hi; omega
      simp [f,hold,N,Nat.div_eq_of_lt (show i<h by omega),Nat.add_sub_assoc l,
        Nat.mul_add_div hp,Nat.div_eq_of_lt (show t-i<h by omega)]
    have r : total v (fun j => f (u+j))=(v:Int)*(x 0*y q) := by
      apply uniform
      intro i hi
      have l : u+i<h := by unfold u v at *; omega
      have a : (N-(u+i))/h=q := by
        apply Nat.div_eq_of_lt_le
        · simp only [N,Nat.mul_succ,Nat.mul_comm q h]; omega
        · simp only [N,Nat.mul_comm (q+1) h,Nat.mul_succ]; unfold u; omega
      simp [f,hold,Nat.div_eq_of_lt l,a]
    have tail : total (h*q+t+1) (fun j => f (h+j)) =
        conv (hold h (fun i => x (i+1))) (hold h y) (h*q+t) := by
      rw [asSum]
      apply congrSum
      intro j _
      have a : (h+j)/h=j/h+1 := by
        rw [show h+j=h*1+j by simp,Nat.mul_add_div hp]; omega
      have b : N-(h+j)=h*q+t-j := by unfold N; rw [Nat.mul_succ]; omega
      simp [f,hold,a,b]
    have part : total h f = (u:Int)*(x 0*y (q+1))+(v:Int)*(x 0*y q) := by
      rw [show h=u+v by unfold u v; omega,splitSum,p,r]
    rw [asSum]
    change total (N+1) f = _
    rw [show N+1=h+(h*q+t+1) by unfold N; rw [Nat.mul_succ]; omega,splitSum,
      part,tail,ih]
    simp only [interp,show prev (conv x y) (q+1)=conv x y q by rfl,conv,Int.mul_add]
    have shift : x 0*y q+prev (conv (fun i => x (i+1)) y) q=conv x y q := by
      cases q <;> simp [prev,conv]
    rw [←shift,Int.mul_add]
    unfold u v
    omega

#print axioms triangle

end GridSearch
