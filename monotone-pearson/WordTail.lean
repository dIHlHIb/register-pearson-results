import WordDual
namespace TripleSearch

/-- The three modes in the segmentation automaton. -/
inductive Mode where
  | ready | same | last
  deriving DecidableEq
open Mode

def feeStep (equal : Bool) : Mode → Mode → Option Nat
  | ready, ready => some 1
  | ready, same => if equal then some 1 else none
  | ready, last => some 1
  | same, ready => some 0
  | same, same => if equal then some 0 else none
  | last, ready => some 0
  | _, _ => none

def plusCost : Option Nat → Option Nat → Option Nat
  | some a, some b => some (a+b)
  | _, _ => none

def bestCost : Option Nat → Option Nat → Option Nat
  | none, b => b
  | a, none => a
  | some a, some b => some (min a b)

abbrev Mat := Mode → Mode → Option Nat
def concat (A B : Mat) : Mat := fun i j =>
  bestCost (plusCost (A i ready) (B ready j))
    (bestCost (plusCost (A i same) (B same j)) (plusCost (A i last) (B last j)))

def stretch : Nat → Mat
  | 0 => fun i j => if i=j then some 0 else none
  | n+1 => concat (stretch n) (feeStep true)

theorem fixedStep : stretch 4=stretch 3 := by
  funext i j
  cases i <;> cases j <;> decide

theorem stable (n : Nat) : stretch (3+n)=stretch 3 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [←Nat.add_assoc,stretch,ih]
    exact fixedStep

/-- After the constant part of the length begins, the certificate
inequality is a cubic. Nonnegative forward differences suffice. -/
def delta (f : Nat → Int) := fun i => f (i+1)-f i

theorem rise {f : Nat → Int} (s : 0≤f 0) (h : ∀ i, 0≤delta f i) :
    ∀ i, 0≤f i := by
  intro i
  induction i with
  | zero => exact s
  | succ n ih =>
    have := h n
    unfold delta at this; omega

theorem cubicTail (f : Nat → Int) (a : 0≤f 0) (b : 0≤delta f 0)
    (c : 0≤delta (delta f) 0) (d : ∀ i, 0≤delta (delta (delta f)) i) :
    ∀ i, 0≤f i := rise a (rise b (rise c d))

def costGap (A B C D : Int) : Nat → Int :=
  fun j => ((A*(j:Int)+B)*(j:Int)+C)*(j:Int)+D

theorem third (A B C D : Int) (j : Nat) :
    delta (delta (delta (costGap A B C D))) j = 6*A := by
  simp only [delta,costGap,Int.natCast_add,Int.natCast_one,Int.mul_add,Int.mul_one,Int.add_mul]
  omega

#print axioms stable
#print axioms cubicTail
#print axioms third
end TripleSearch
