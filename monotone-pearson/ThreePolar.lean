import SharpExact
namespace TripleSearch.Lag
open BlockError Coherent CorrelationKernel MarginRaw PatternBound Trace

structure Quadratic where
  a : Int
  b : Int
  c : Int
deriving Repr, DecidableEq

def Quadratic.test (q : Quadratic) (x y : Int) :=
  q.a*(x*x)+2*(q.b*(x*y))+q.c*(y*y)

def Quadratic.polar (q : Quadratic) (s t : Int) :=
  64*q.a+8*(q.b*(s+t))+q.c*(s*t)

def Quadratic.swap (q : Quadratic) : Quadratic := ⟨q.c,q.b,q.a⟩

theorem polarLaw (q : Quadratic) (s t u v : Int) :
    q.test (8*(u+v)) (s*u+t*v) =
      q.polar s s*(u*u) + 2*(q.polar s t*(u*v)) + q.polar t t*(v*v) := by
  simp only [Quadratic.test,Quadratic.polar,show (64:Int)=8*8 by decide,
    Int.add_mul,Int.mul_add,Int.mul_assoc,Int.mul_left_comm q.a 8,Int.mul_left_comm q.b 8,
    Int.mul_left_comm u 8,Int.mul_left_comm v 8,Int.mul_left_comm u s,Int.mul_left_comm v s,
    Int.mul_left_comm u t,Int.mul_left_comm v t,Int.mul_left_comm t s,Int.mul_left_comm v u,
    Int.mul_comm v u]
  omega

def covers (p q : Quadratic) (i : Int) : Bool :=
  decide (p.polar i i≤q.polar i i ∧ p.polar i (i+1)≤q.polar i (i+1) ∧
    p.polar (i+1) (i+1)≤q.polar (i+1) (i+1))

theorem interval (p q : Quadratic) (i x y : Int)
    (ok : covers p q i=true) (lo : i*x≤8*y) (hi : 8*y≤(i+1)*x) :
    p.test x y≤q.test x y := by
  let u := (i+1)*x-8*y
  let v := 8*y-i*x
  have up : 0≤u := by unfold u;omega
  have vp : 0≤v := by unfold v;omega
  have left : u+v=x := by unfold u v;rw [Int.add_mul,Int.one_mul];omega
  have right : i*u+(i+1)*v=8*y := by
    unfold u v
    simp only [Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,Int.one_mul]; omega
  obtain ⟨a,b,c⟩ := of_decide_eq_true ok
  have h : p.test (8*x) (8*y)≤q.test (8*x) (8*y) := by
    rw [←left,←right,polarLaw,polarLaw]
    exact Int.add_le_add (Int.add_le_add
      (Int.mul_le_mul_of_nonneg_right a (RampEnergy.sqn _))
      (Int.mul_le_mul_of_nonneg_left
        (Int.mul_le_mul_of_nonneg_right b (Int.mul_nonneg up vp)) (by decide)))
      (Int.mul_le_mul_of_nonneg_right c (RampEnergy.sqn _))
  have scale (f : Quadratic) : f.test (8*x) (8*y)=64*f.test x y := by
    unfold Quadratic.test
    rw [Int.mul_add,Int.mul_add 64,show (64:Int)=8*8 by decide]
    congr 1
    · congr 1 <;> ac_rfl
    ac_rfl
  rw [scale,scale] at h
  omega

#print axioms polarLaw
#print axioms interval
end TripleSearch.Lag
