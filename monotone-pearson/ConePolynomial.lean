import MotifSum
namespace TripleSearch.Frame
open BlockError Coherent CorrelationKernel
open Ledger MarginRaw PatternBound Trace
open Universal


/-- Homogeneous evaluation, with the exponent of the second variable
    increasing along the coefficient list. -/
def form : Vec → Int → Int → Int
  | [],_,_ => 0
  | a::p,x,y => a*x^p.length+y*form p x y

theorem addLength (p q : Vec) (e : p.length=q.length) : (add p q).length=p.length := by
  induction p generalizing q with
  | nil => cases q <;> simp_all [add]
  | cons a p ih =>
    cases q with
    | nil => simp at e
    | cons b q => simp only [List.length_cons,Nat.succ.injEq] at e; simp [add,ih _ e]

theorem formAdd (p q : Vec) (e : p.length=q.length) (x y : Int) :
    form (add p q) x y=form p x y+form q x y := by
  induction p generalizing q with
  | nil => cases q <;> simp_all [add,form]
  | cons a p ih =>
    cases q with
    | nil => simp at e
    | cons b q =>
      simp only [List.length_cons,Nat.succ.injEq] at e
      rw [add,form,addLength p q e,ih _ e,form,form,e,Int.mul_add,Int.add_mul];omega

theorem formScale (v : Int) (p : Vec) (x y : Int) :
    form (mul v p) x y=v*form p x y := by
  induction p with
  | nil => simp [mul,form]
  | cons a p ih =>
    rw [show mul v (a::p)=(v*a)::mul v p by rfl,form,ih,form]
    simp only [mul,List.length_map,Int.mul_add,Int.mul_assoc,Int.mul_left_comm y v]

theorem formZero (p : Vec) (x y : Int) :
    form (p++[0]) x y=x*form p x y := by
  induction p with
  | nil => simp [form]
  | cons a p ih =>
    simp only [List.cons_append,form,List.length_append,List.length_cons,List.length_nil,ih,
      Int.pow_succ,Int.mul_add,Int.mul_assoc,Int.mul_left_comm y x]
    congr 1
    ac_rfl

def linear (a b : Int) (p : Vec) := add (mul a (p++[0])) (mul b (0::p))

theorem linearSize (a b : Int) (p : Vec) : (linear a b p).length=p.length+1 := by
  unfold linear
  rw [addLength] <;> simp [mul]

theorem linearEq (a b : Int) (p : Vec) (x y : Int) :
    form (linear a b p) x y=(a*x+b*y)*form p x y := by
  unfold linear
  rw [formAdd _ _ (by simp [mul]),formScale,formScale,formZero,form]
  simp only [Int.zero_mul,Int.zero_add,Int.add_mul,Int.mul_assoc]

def linPow (a b : Int) : Nat → Vec
  | 0 => [1]
  | k+1 => linear a b (linPow a b k)

theorem powSize (a b : Int) (k : Nat) : (linPow a b k).length=k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [linPow,linearSize,ih]

theorem powEq (a b : Int) (k : Nat) (x y : Int) :
    form (linPow a b k) x y=(a*x+b*y)^k := by
  induction k with
  | zero => simp [linPow,form]
  | succ k ih => rw [linPow,linearEq,ih,Int.pow_succ,Int.mul_comm]

#print axioms linearEq
#print axioms powEq
end TripleSearch.Frame
