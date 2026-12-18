import GameRatio
namespace TripleSearch.Frame
open BlockError Coherent CorrelationKernel
open Ledger MarginRaw PatternBound Trace
open Universal


def population : Nat → Nat → Nat
  | 0,_ => 0
  | m+1,i => i%2+population m (i/2)

def majority (n i : Nat) : Bool := decide (n<2*population n i)
def spin (i : Nat) := 2*(population 5 i:Int)-5

def flips (w : Nat) : Nat :=
  let m := majority 5 (w/2)
  if mag (spin (w/2))≠1 then 0
  else if majority 5 w=m then (if majority 5 (w/4)=m then 1 else 19)
  else if majority 5 (w/4)=m then 19 else 150

def positiveCount (w : Nat) : Nat :=
  if majority 5 (w/2) then 1000-flips w else flips w

def activeScore (w : Nat) : Int :=
  spin (w/2)*(2*(positiveCount w:Int)-1000)

theorem payoff5 :
    ((List.range 128).map activeScore).sum=236756 ∧
    827^2*128^2*5<236756^2 := by decide +kernel

theorem disagree3 : 2*1454^2+3*92^2<6*842^2 := by decide

theorem flipBounds : ∀ w∈List.range 128, positiveCount w≤1000 := by decide +kernel


#print axioms payoff5
#print axioms disagree3
#print axioms flipBounds
end TripleSearch.Frame
