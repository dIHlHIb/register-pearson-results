import PeriodicMix
namespace TripleSearch

namespace Repetition
open Coherent CorrelationKernel PatternBound Carrier MarginRaw PieceSigns BlockError

theorem shifts (D : Seq) (n : Nat) :
    total n (fun i => D i-D (i+1))=D 0-D n := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, ih]; omega

def tensor (d : Nat) (f : Nat → Seq) := total d (fun i => total d (f i))

theorem rankOne (d : Nat) (x y : Seq) :
    tensor d (fun i j => x i*y j) = total d x * total d y := by
  unfold tensor
  simp only [PatternBound.left, Carrier.factor]

theorem sums (d : Nat) (f g : Nat → Seq) :
    tensor d (fun i j => f i j+g i j) = tensor d f + tensor d g := by
  simp only [tensor,Carrier.add]

theorem constant (d : Nat) (c : Int) :
    tensor d (fun _ _ => c) = (d:Int)*d*c := by
  simp only [tensor,Carrier.flat,Int.mul_assoc]

theorem single (d : Nat) (c : Int) :
    tensor (d+1) (fun i j => if i=0 then (if j=d then c else 0) else 0)=c := by
  have e : total d (fun j => if j=d then c else 0)=0 := by
    have e' : ∀ n, n≤d → total n (fun j => if j=d then c else 0)=0 := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ n ih =>
        intro h
        rw [total, ih (by omega), if_neg (by omega)]; simp
    exact e' d (Nat.le_refl _)
  have go : ∀ n, tensor (n+1) (fun i j => if i=0 then (if j=n then c else 0) else 0) =
      total (n+1) (fun j => if j=n then c else 0) := by
    intro n
    have g : ∀ k, total (k+1) (fun i => total (n+1) (fun j =>
      if i=0 then (if j=n then c else 0) else 0))=total (n+1) (fun j => if j=n then c else 0) := by
      intro k
      induction k with
      | zero => rw [total, total.eq_1]; simp
      | succ k ih => rw [total, ih]; simp only [Nat.succ_ne_zero, ↓reduceIte, Carrier.flat,
                         Int.mul_zero, Int.add_zero]
    exact g n
  rw [go, total, e]; simp

/-- Linear part of a polarized square after clearing denominators.
The omitted quadratic term is concentrated on the one boundary pair. -/
theorem polar (d : Nat) (A D : Seq) (t k : Int) :
    let C := fun i => D i-D (i+1)
    let U := fun i => k*A i+t*C i
    tensor d (fun i j => U i*U j+(-(t*C i)*(t*C j)))+
      (t*t)*((D 0-D d)*(D 0-D d)) =
    (k*total d A+t*(D 0-D d))*(k*total d A+t*(D 0-D d)) := by
  intro C U
  rw [sums,rankOne,rankOne]
  have hu : total d U=k*total d A+t*(D 0-D d) := by
    unfold U C
    rw [Carrier.add,PatternBound.left,PatternBound.left,shifts]
  have hn : total d (fun i => -(t*C i))= -(t*(D 0-D d)) := by
    simp only [←Int.neg_mul,PatternBound.left,C, shifts]
  rw [hu,hn,PatternBound.left,show total d C=D 0-D d from shifts D d,Int.neg_mul,
    show t*(D 0-D d)*(t*(D 0-D d))=t*t*((D 0-D d)*(D 0-D d)) by ac_rfl]
  omega

theorem calibrate (d k a : Int) :
    k*k+price4 d k a-4*(a*a)=k*(6*(d*a)) := by
  rw [show k*(6*(d*a))=6*(d*(a*k)) by ac_rfl]
  unfold price4
  omega

theorem erased (x y c b k t : Int) :
    (k*x+t*c)*(k*y+t*b)+(-(t*c)*(t*b)) =
    k*k*(x*y)+k*t*(x*b+c*y) := by
  rw [Int.add_mul,Int.mul_add,Int.mul_add,Int.neg_mul,Int.mul_add (k*t)]
  rw [show k*x*(k*y)=k*k*(x*y) by ac_rfl,show k*x*(t*b)=k*t*(x*b) by ac_rfl,
    show t*c*(k*y)=k*t*(c*y) by ac_rfl]
  omega

/-- For a single projected coordinate the d² two-stream certificates
produce a square. g is arbitrary (the length correction), b is the
constant 72 in the scalar term. Use g=b=0 for other coordinates. -/
theorem recovery (n : Nat) (A D : Seq) (k a g b : Int) :
    let d := n+1
    let t := 6*((d:Int)*a)
    let C := fun i => D i-D (i+1)
    let M := (d:Int)*d*(a*a)
    let e := D 0-D d
    let u := k*total d A+t*e
    tensor d (fun i j =>
      ((k*k*(A i*A j)+k*t*(A i*C j+C i*A j)) + (-(a*a)*g)) +
      (if i=0 then (if j=n then M*(g-b+36*(e*e)) else 0) else 0))=
      u*u-M*b := by
  intro d t C M e u
  rw [sums,sums,single,constant]
  have h : tensor d (fun i j => k*k*(A i*A j)+k*t*(A i*C j+C i*A j))+
      t*t*(e*e)=u*u := by
    simp only [←erased]
    exact polar d A D t k
  have ht : t*t= M*36 := by
    unfold t M
    rw [show (36:Int)=6*6 by decide]
    ac_rfl
  rw [show (d:Int)*d*(-(a*a)*g)= -(M*g) by unfold M; rw [Int.neg_mul,Int.mul_neg,←Int.mul_assoc],
      Int.mul_add M,Int.mul_sub M,←Int.mul_assoc M 36,←ht]
  omega

theorem tripleCharge (d : Nat) (c : Seq) :
    tensor d (fun i j => c i+c j)=2*((d:Int)*total d c) := by
  rw [sums]
  simp only [tensor,Carrier.flat,PatternBound.left]
  omega

#print axioms shifts
#print axioms rankOne
#print axioms sums
#print axioms constant
#print axioms single
#print axioms polar
#print axioms calibrate
#print axioms erased
#print axioms recovery
#print axioms tripleCharge
end Repetition
end TripleSearch
