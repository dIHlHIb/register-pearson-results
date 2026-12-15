import GolayBlocks
namespace TripleSearch

namespace Trains
open Ledger Coherent BlockError CorrelationKernel

def tilt (h : Nat) : Seq := fun i => h+h-(1:Int)-((i:Int)+i)
def step (h : Nat) : Seq := fun i => if i<h then 1 else -1
def prim (h d n : Nat) : Int := n*((h:Int)+h-n-d-d)

theorem primitive (h d n : Nat) :
    total n (fun i => tilt h (i+d))=prim h d n := by
  induction n with
  | zero => simp [total,prim]
  | succ n ih =>
    rw [total,ih]
    simp only [tilt,prim,Int.natCast_succ,Int.natCast_add,Int.add_mul,
      Int.mul_add,Int.mul_sub,Int.one_mul,Int.mul_one]
    omega

theorem splitTilt (h d m n : Nat) (hm : n≤2*h) (fit : m≤n) :
    total (2*h) (fun i => if i<n then (if i<m then tilt h (i+d)
      else -tilt h (i+d)) else 0) = 2*prim h d m - prim h d n := by
  let f := fun i => tilt h (i+d)
  let g := fun i => if i<m then f i else 0
  have u := truncate m n g fit (by intro i hi _; simp [g,show ¬i<m by omega])
  have v : total m g=prim h d m :=
    (congrSum m g f (by intro i hi; simp [g,hi])).trans (primitive _ _ _)
  rw [truncate n _ _ hm (by intro i hi _; simp [show ¬i<n by omega])]
  have eq : total n (fun i => if i<n then (if i<m then tilt h (i+d)
      else -tilt h (i+d)) else 0) =
      total n (fun i => 2*g i+ -1*f i) := by
    apply congrSum; intro i hi
    simp only [g,f,if_pos hi,Int.neg_mul,Int.one_mul]
    split <;> omega
  rw [eq,Carrier.add,PatternBound.left,PatternBound.left,u,v]
  have := primitive h d n
  unfold f; omega

def response (h d : Nat) : Int :=
  if d≤h then 2*((h:Int)*h)-2*((h:Int)*d)-(d:Int)*d
  else if d≤2*h then (d:Int)*d-2*((h:Int)*d) else 0

theorem value (h d : Nat) :
    2*prim h 0 (h-d)-prim h 0 (2*h-d)=response h d ∧
    2*prim h d (min h (2*h-d))-prim h d (2*h-d)=response h d := by
  by_cases a : d≤h
  · rw [response,if_pos a,Nat.min_eq_left (by omega)]
    simp only [prim,Int.ofNat_sub a,Int.ofNat_sub (show d≤2*h by omega),
      show (↑(2*h):Int)=(h:Int)+h by omega,Int.natCast_add,Int.natCast_zero,
      Int.add_mul,Int.sub_mul,Int.mul_add,Int.mul_sub,Int.mul_zero,Int.mul_comm (d:Int) (h:Int)]
    omega
  by_cases b : d≤2*h
  · rw [response,if_neg a,if_pos b,Nat.min_eq_right (by omega),show h-d=0 by omega]
    simp only [prim,Int.ofNat_sub b,show (↑(2*h):Int)=(h:Int)+h by omega,Int.natCast_add,
      Int.natCast_zero,Int.add_mul,Int.sub_mul,Int.mul_add,Int.mul_sub,Int.mul_zero,
      Int.zero_mul,Int.mul_comm (d:Int) (h:Int)]
    omega
  simp [prim,response,a,b,show h-d=0 by omega,show 2*h-d=0 by omega]

theorem kernel (h d : Nat) :
    slide (2*h) d (tilt h) (step h)=response h d ∧
    slide (2*h) d (step h) (tilt h)=response h d := by
  constructor
  · rw [←(value h d).1,←splitTilt h 0 (h-d) (2*h-d) (by omega) (by omega)]
    apply congrSum; intro i _
    simp only [step, Nat.add_zero,show (i+d<2*h)=(i<2*h-d) by apply propext;omega,
      show (i+d<h)=(i<h-d) by apply propext;omega]
    split <;> (try split) <;> simp_all <;> split <;> first | rfl | omega
  · rw [←(value h d).2,←splitTilt h d (min h (2*h-d)) (2*h-d) (by omega) (by omega)]
    apply congrSum; intro i _
    simp only [step,show (i+d<2*h)=(i<2*h-d) by apply propext;omega,
      Nat.lt_min]
    split <;> (try split) <;> simp_all <;> split <;> first | rfl | omega

#print axioms primitive
#print axioms splitTilt
#print axioms value
#print axioms kernel
end Trains
end TripleSearch
