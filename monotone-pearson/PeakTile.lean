import GolayOracle
namespace TripleSearch

namespace Trains
open Ledger Coherent BlockError CorrelationKernel

structure Tile where
  count : Nat
  bits : Nat
  runs : List Ramp

def Tile.sign (v : Tile) : Seq := fun i => if v.bits.testBit i then 1 else -1
def Tile.span (v : Tile) := length v.runs
def Tile.wave (v : Tile) := body v.runs
def Tile.out (v : Tile) (d : Nat) : Int :=
  (v.count:Int)*(slide v.span d v.sign v.wave + slide v.span d v.wave v.sign)

def K : List Tile → Nat
  | [] => 0
  | v::vs => v.count*v.runs.length+K vs

def E : List Tile → Int
  | [] => 0
  | v::vs => (v.count:Int)*total v.span (fun i => v.wave i*v.wave i)+E vs

def traceScore : List Tile → Nat → Int
  | [],_ => 0
  | v::vs,d => v.out d+traceScore vs d

def admissible (p : Nat) (v : Tile) :=
  decide (0<v.count ∧ 0<v.span ∧ v.span≤p) && v.runs.all (fun r => decide (0<r.len))

theorem tileAP (v : Tile) : AP v.wave v.span v.runs.length := bodyAP _

theorem shiftedOut (p d : Nat) (f g : Seq) (zero : p≤d) : slide p d f g=0 :=
  zeros p _ (by intro i _; simp [show ¬i+d<p by omega])

theorem flatTail (vs : List Tile) (p d : Nat)
    (ok : vs.all (admissible p)=true) (big : p≤d) : traceScore vs d=0 := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.all_cons,Bool.and_eq_true,admissible,decide_eq_true_eq] at ok
    have q : v.span≤d := Nat.le_trans ok.1.1.2.2 big
    rw [traceScore,Tile.out,shiftedOut _ _ _ _ q,shiftedOut _ _ _ _ q,ih ok.2]
    simp

def off (vs : List Tile) (p : Nat) :=
  (List.range p).all fun i => decide (traceScore vs (i+1)=0)

theorem flat (vs : List Tile) (p d : Nat) (ok : vs.all (admissible p)=true)
    (vanish : off vs p=true) (hd : 0<d) : traceScore vs d=0 := by
  by_cases hi : p≤d
  · exact flatTail _ _ _ ok hi
  cases d with
  | zero => omega
  | succ d =>
    exact of_decide_eq_true (List.all_eq_true.mp vanish d (List.mem_range.mpr (by omega)))

#print axioms tileAP
#print axioms shiftedOut
#print axioms flatTail
#print axioms flat
end Trains
end TripleSearch
