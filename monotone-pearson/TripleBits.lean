import TripleMoments
import BinaryDistance
namespace TripleSearch

open Coherent CorrelationKernel PatternBound Carrier MarginRaw PieceSigns BlockError

def node (x : Nat → Bool) (i : Nat) := state (x i) (x (i+1))
def gradient (x : Nat → Bool) (i : Nat) := node x (i+1)-node x i
def rising (f : Seq) (l : Nat) :=
  total l (fun j => (2*(j:Int)-(l:Int)+1)*f j)
def opposite (x : Nat → Bool) : Nat → Bool := fun i => !(x i)

theorem telescope (x : Nat → Bool) (l : Nat) :
    total l (gradient x) = node x l-node x 0 := by
  induction l with
  | zero => simp [total]
  | succ l ih => rw [total,ih,gradient]; omega

theorem slopeIdentity (x : Nat → Bool) (n : Nat) :
    rising (gradient x) (n+1) =
      (node x 0+node x (n+1))*(n:Int)-2*total n (fun j => node x (j+1)) := by
  have h : total (n+1) (fun i => (i:Int)*gradient x i) =
      node x (n+1)*(n:Int)-total n (fun j => node x (j+1)) := by
    induction n with
    | zero => simp [total]
    | succ n ih =>
      rw [total,ih,total.eq_2 _ n,gradient]
      simp only [Int.natCast_add,Int.natCast_one,Int.mul_add,Int.add_mul,Int.mul_one,
        Int.one_mul,Int.mul_sub,Int.mul_comm (n:Int)]
      omega
  unfold rising
  simp only [Int.sub_mul,Int.add_mul,Int.one_mul,Int.mul_assoc,Carrier.add,Carrier.sub,left]
  rw [h,telescope]
  simp only [Int.natCast_add,Int.natCast_one,Int.add_mul,Int.mul_sub,Int.one_mul,Int.mul_comm (n:Int)]
  omega

theorem topside (x : Nat → Bool) (n : Nat) :
    rising (gradient x) (n+2) ≤
      top (x 0) (x 1) (x (n+2)) (x (n+3)) (n+2:Nat) := by
  have e (g : Nat → Bool) (m : Nat) :
      0≤total m (fun j => bit (g j)) := by
    apply nonneg; intro i _; simp [bit]
  have u := e (fun j => x (j+2)) n
  have eq : total (n+1) (fun j => node x (j+1)) =
      1000000*(bit (x 1)+total n (fun j => bit (x (j+2)))) +
      236127*(total n (fun j => bit (x (j+2)))+bit (x (n+2))) := by
    simp only [node,state,lin,Carrier.add,left]
    have k : total (n+1) (fun i => bit (x (i+1))) =
        bit (x 1)+total n (fun j => bit (x (j+2))) := by
      rw [Nat.add_comm n 1,splitSum]
      simp only [total,Int.zero_add,Nat.add_comm 1]
    rw [k,total]
  rw [slopeIdentity,eq]
  simp only [top,node,Nat.zero_add,Int.natCast_add,Int.natCast_one,show ((2:Nat):Int)=2 by rfl]
  change _ ≤ (_+state (x (n+2)) (x (n+2+1)))*_ - 2*state (x 1) (x (n+2))
  rw [show (n:Int)+2-1 = (n:Int)+1 by omega]
  have k : state (x 1) (x (n+2))=1000000*bit (x 1)+236127*bit (x (n+2)) := rfl
  rw [k]
  apply Int.sub_le_sub_left
  omega
def price (x : Nat → Bool) (l : Nat) :=
  cap rounded (x 0) (x 1) (x l) (x (l+1))

def goodCost (x : Nat → Bool) (l : Nat) :=
  let s := total l (gradient x)
  let t := rising (gradient x) l
  let k := (l:Int)*l-1
  6*(s*s)*k+18*(t*t) ≤ price x l*l*k

theorem orientedCost (x : Nat → Bool) (n : Nat)
    (a : 0 ≤ rising (gradient x) (n+2)) : goodCost x (n+2) := by
  have g := momentBound (x 0) (x 1) (x (n+2)) (x (n+3)) (n+2:Nat) (by omega)
  have h := Int.mul_self_le_mul_self a (topside x n)
  unfold goodCost price
  rw [telescope]
  change 6*((state (x (n+2)) (x (n+3))-state (x 0) (x 1))*
    (state (x (n+2)) (x (n+3))-state (x 0) (x 1)))*_+_ ≤
    cap rounded (x 0) (x 1) (x (n+2)) (x (n+3))*_*_
  dsimp only at g
  omega

theorem completeCost (x : Nat → Bool) (n : Nat) : goodCost x (n+2) := by
  by_cases u : 0≤rising (gradient x) (n+2)
  · exact orientedCost x n u
  have t (i : Nat) : node (opposite x) i=1236127-node x i := by
    unfold node opposite
    cases x i <;> cases x (i+1) <;> decide
  have e : gradient (opposite x) = fun j => 0-gradient x j := by
    funext j; unfold gradient; rw [t,t]; omega
  have r : rising (gradient (opposite x)) (n+2)= -rising (gradient x) (n+2) := by
    simp only [rising,e,Int.mul_sub,Int.mul_zero,Carrier.sub,Carrier.flat]; rw [Int.zero_sub]
  have c := orientedCost (opposite x) n (by rw [r]; omega)
  have a : price (opposite x) (n+2)=price x (n+2) := by
    simp only [price,coefficient,opposite]
    cases x 0 <;> cases x 1 <;> cases x (n+2) <;> cases x (n+2+1) <;> rfl
  dsimp only [goodCost] at c
  rw [a,r,e,Carrier.sub,Carrier.flat,Int.mul_zero,Int.zero_sub,Int.neg_mul_neg,Int.neg_mul_neg] at c
  exact c

theorem lengthOne (x : Nat → Bool) :
    6*(gradient x 0*gradient x 0) ≤ price x 1 := by
  have h := (roundedOK (x 0) (x 1) (x 1) (x 2)).2 rfl
  have f : lin (bit (x 1)-bit (x 0)) (bit (x 2)-bit (x 1))=gradient x 0 := by
    unfold gradient node state
    simp only [lin,Nat.zero_add,Int.mul_sub,show 1+(1:Nat)=2 by rfl]; omega
  simp only [sqSum,factor,f] at h
  exact h

#print axioms telescope
#print axioms slopeIdentity
#print axioms completeCost
#print axioms lengthOne
end TripleSearch
