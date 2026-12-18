import MotifFrame
namespace TripleSearch.Frame
open BlockError Coherent CorrelationKernel
open Ledger MarginRaw PatternBound Trace
open Universal


variable {n : Nat} {f x : Seq}

theorem cascade (v u : Vec) (x : Seq) :
    tapSum (convolution v u) x = tapSum v (tapSum u x) := by
  funext i
  induction v generalizing i with
  | nil => rfl
  | cons a v ih =>
    rw [convolution,additive,scalar]
    simp only [tapSum,ih,Int.zero_mul,Int.zero_add]

theorem tapAppend (v u : Vec) (x : Seq) (i : Nat) :
    tapSum (v++u) x i=tapSum v x i+tapSum u x (i+v.length) := by
  induction v generalizing i with
  | nil => simp [tapSum,zero]
  | cons a v ih =>
    simp only [List.cons_append,tapSum,List.length_cons,ih]
    rw [show i+1+v.length=i+(v.length+1) by omega,Int.add_assoc]

theorem shiftTap (x : Seq) (d : Nat) (v : Vec) :
    shift (tapSum v x) d=tapSum v (shift x d) := by
  funext i
  induction v generalizing i with
  | nil => rfl
  | cons a v ih =>
    rw [shift,tapSum,tapSum];dsimp only
    rw [shift,←ih,shift,Nat.add_assoc]

theorem rotated (p : PeriodicAt n x) (d : Nat) : PeriodicAt n (shift x d) := by
  intro i;rw [shift,shift,←Nat.add_assoc,p]

theorem adjointList (v : Vec) (a : PeriodicAt n f) (b : PeriodicAt n x) :
    Universal.inner f (tapSum v x) n =
    Universal.inner (tapSum v.reverse f) (shift x (v.length-1)) n := by
  induction v generalizing x with
  | nil => simp [Universal.inner,tapSum,zero,Carrier.flat]
  | cons c v ih =>
    have t := ih (rotated b 1)
    have g : PeriodicAt n (fun i => f i*(c*x i)) := by
      intro i;dsimp only;rw [a,b]
    cases v with
    | nil =>
      simp only [Universal.inner,List.reverse_cons,List.reverse_nil,List.nil_append,
        List.length_cons,List.length_nil,tapSum,zero,Int.add_zero,Nat.sub_self,start]
      apply congrSum;intro i _;ac_rfl
    | cons d v =>
      let u := d::v
      have L (i : Nat) : tapSum (c::u) x i=c*x i+tapSum u (shift x 1) i := by
        rw [tapSum,←shiftTap];dsimp only;rw [shift,Nat.add_comm 1 i]
      have r (i : Nat) :
          tapSum (c::u).reverse f i=tapSum u.reverse f i+c*f (i+u.length) := by
        rw [List.reverse_cons,tapAppend,List.length_reverse]
        simp [tapSum,zero]
      change Universal.inner f (tapSum (c::u) x) n=_
      have q : Universal.inner f (tapSum u (shift x 1)) n=
          Universal.inner (tapSum u.reverse f) (shift x u.length) n := by
        rw [t,move];simp [u,Nat.add_comm]
      change _=Universal.inner (tapSum (c::u).reverse f) (shift x u.length) n
      unfold Universal.inner at *
      simp only [L,r,Int.mul_add,Int.add_mul,Carrier.add,q]
      rw [Int.add_comm,←roll g u.length]
      congr 1;apply congrSum;intro i _;rw [shift,Nat.add_comm u.length i];ac_rfl


#print axioms cascade
#print axioms adjointList
end TripleSearch.Frame
