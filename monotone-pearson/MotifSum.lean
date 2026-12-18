import FrameIdentity
namespace TripleSearch.Frame
open BlockError Coherent CorrelationKernel
open Ledger MarginRaw PatternBound Trace
open Universal


abbrev Vec := List Int

def add : Vec → Vec → Vec
  | [],y => y
  | x,[] => x
  | a::x,b::y => (a+b)::add x y

def mul (a : Int) (x : Vec) := x.map (fun v => a*v)
def tapSum : Vec → Seq → Seq
  | [],_ => zero
  | a::x,f => fun i => a*f i+tapSum x f (i+1)

theorem additive (x y : Vec) (f : Seq) (i : Nat) :
    tapSum (add x y) f i=tapSum x f i+tapSum y f i := by
  induction x generalizing i y with
  | nil => simp [tapSum,add,zero]
  | cons a x ih =>
    cases y with
    | nil => simp [tapSum,add,zero]
    | cons b y => simp only [add,tapSum,ih,Int.add_mul];omega

theorem scalar (a : Int) (x : Vec) (f : Seq) (i : Nat) :
    tapSum (mul a x) f i=a*tapSum x f i := by
  induction x generalizing i with
  | nil => simp [tapSum,mul,zero]
  | cons b x ih =>
    unfold mul at *
    simp only [List.map_cons,tapSum,ih,Int.mul_add,Int.mul_assoc]

theorem cyclicTap {n : Nat} {f : Seq} (h : PeriodicAt n f) (x : Vec) :
    PeriodicAt n (tapSum x f) := by
  induction x with
  | nil => intro i;rfl
  | cons a y ih =>
    intro i;simp only [tapSum];rw [h,show i+n+1=i+1+n by omega,ih]

def kernel (x : Vec) (f g : Seq) (n : Nat) :=
  total n (fun i => f i*tapSum x g i+tapSum x f i*g i)

theorem sumK (x y : Vec) (f g : Seq) (n : Nat) :
    kernel (add x y) f g n=kernel x f g n+kernel y f g n := by
  unfold kernel
  rw [←Carrier.add];apply congrSum;intro i _
  rw [additive,additive,Int.mul_add,Int.add_mul];omega

theorem scaleK (a : Int) (x : Vec) (f g : Seq) (n : Nat) :
    kernel (mul a x) f g n=a*kernel x f g n := by
  unfold kernel
  rw [←PatternBound.left];apply congrSum;intro i _
  rw [scalar,scalar,Int.mul_add a]
  congr 1 <;> ac_rfl


#print axioms sumK
#print axioms scaleK
end TripleSearch.Frame
