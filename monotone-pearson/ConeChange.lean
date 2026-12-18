import ConePolynomial
namespace TripleSearch.Frame
open BlockError Coherent CorrelationKernel
open Ledger MarginRaw PatternBound Trace
open Universal


def transform (a b c d : Int) : Vec → Vec
  | [] => []
  | v::p => add (mul v (linPow a b p.length)) (linear c d (transform a b c d p))

theorem changeSize (a b c d : Int) (p : Vec) :
    (transform a b c d p).length=p.length := by
  induction p with
  | nil => rfl
  | cons v p ih =>
    rw [transform,addLength] <;> simp [mul,powSize,linearSize,ih]

theorem changeEq (a b c d : Int) (p : Vec) (x y : Int) :
    form (transform a b c d p) x y=form p (a*x+b*y) (c*x+d*y) := by
  induction p with
  | nil => rfl
  | cons v p ih =>
    rw [transform,formAdd _ _ (by simp [mul,powSize,linearSize,changeSize]),
      formScale,powEq,linearEq,ih,form]

theorem timesPow (x y : Int) (k : Nat) : (x*y)^k=x^k*y^k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Int.pow_succ,ih,Int.pow_succ,Int.pow_succ];ac_rfl

theorem doubleForm (p : Vec) (x y : Int) :
    form p (2*x) (2*y)=2^(p.length-1)*form p x y := by
  induction p with
  | nil => simp [form]
  | cons a p ih =>
    cases p with
    | nil => simp [form]
    | cons b p =>
      rw [form,ih,timesPow]
      conv => rhs; arg 2; rw [form]
      simp only [List.length_cons,Nat.add_sub_cancel,Int.mul_add]
      congr 1
      · ac_rfl
      · rw [Int.pow_succ];ac_rfl

theorem positiveList {p : Vec} (h : ∀ i∈p, 0≤i) (x y : Int) (a : 0≤x) (b : 0≤y) :
    0≤form p x y := by
  induction p with
  | nil => exact Int.le_refl _
  | cons v p ih =>
    rw [form]
    exact Int.add_nonneg (Int.mul_nonneg (h _ (by simp)) (Int.pow_nonneg a))
      (Int.mul_nonneg b (ih (fun i w => h i (by simp [w]))))


#print axioms changeEq
#print axioms doubleForm
end TripleSearch.Frame
