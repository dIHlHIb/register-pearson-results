import WordBracket
namespace TripleSearch

namespace FourWindow
open Mode Replace
open Coherent CorrelationKernel PatternBound Carrier MarginRaw PieceSigns BlockError

/-- Four times the potential for pattern 0110. -/
def middle (a b c : Bool) (q : Mode) : Int :=
  if a=b then
    if b=c then (if q=ready then 2 else 0)
    else if q=ready then 5 else if q=same then 1 else 3
  else if b=c then (if q=ready then 3 else 1)
  else if q=ready then 4 else 2

def contrast (a b c d : Bool) : Int :=
  - (a.toNat:Int) + b.toNat + c.toNat - d.toNat

theorem localBound (a b c d : Bool) (p q : Mode) :
    Transition p q a b →
    (contrast a b c d)*(contrast a b c d) ≤
      4*(tick p:Int)+middle b c d q-middle a b c p := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases p <;> cases q <;>
    unfold Transition <;> decide

def raw (x : Nat → Bool) (i : Nat) :=
  contrast (x i) (x (i+1)) (x (i+2)) (x (i+3))

def value (x : Nat → Bool) (q : Nat → Mode) (i : Nat) :=
  middle (x i) (x (i+1)) (x (i+2)) (q i)

theorem textPath {x : Nat → Bool} {q : Nat → Mode} {n : Nat} (leg : legal q x n) :
    total n (fun i => raw x i*raw x i) ≤
      4*(cost q n:Int)+value x q n-value x q 0 := by
  induction n with
  | zero => simp [total,cost]
  | succ n ih =>
    have a := ih (fun i h => leg i (by omega))
    have b : raw x n*raw x n ≤ 4*(tick (q n):Int)+value x q (n+1)-value x q n :=
      localBound _ _ _ _ _ _ (leg n (by omega))
    rw [total,cost,Int.natCast_add]; omega

theorem textClosed {x : Nat → Bool} {q : Nat → Mode} {n : Nat} (leg : legal q x n)
    (bits : ∀ i, i<3 → x (n+i)=x i) (wrap : q n=q 0) :
    total n (fun i => raw x i*raw x i) ≤ 4*(cost q n:Int) := by
  have b : value x q n = value x q 0 := by
    unfold value
    have a := bits 0 (by decide)
    simp only [Nat.add_zero] at a
    rw [a,bits 1 (by decide),bits 2 (by decide),wrap]
  have := textPath leg; omega

#print axioms localBound
#print axioms textPath
#print axioms textClosed
end FourWindow
end TripleSearch
