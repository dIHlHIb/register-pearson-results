import ShortRows
namespace TripleSearch.Frame
open BlockError Coherent CorrelationKernel
open Ledger MarginRaw PatternBound Trace
open Universal

set_option maxRecDepth 4000
set_option maxHeartbeats 1600000
theorem row4 : inspectRows 4=true := by decide +kernel
#print axioms row4

theorem row5 : inspectRows 5=true := by decide +kernel
#print axioms row5

theorem row6 : inspectRows 6=true := by decide +kernel
#print axioms row6

theorem row7 : inspectRows 7=true := by decide +kernel
#print axioms row7

theorem row8 : inspectRows 8=true := by decide +kernel
#print axioms row8

theorem medium (m : Nat) (l : 4≤m) (h : m≤8) (a b : Int) (ha : 0≤a) (hb : 0≤b) :
    1000000*(support (sample m) a b*support (sample m) a b)≤
      targetSq m*((2:Int)^m*2^m)*(m*(a*a)+lineCost m*(b*b)) := by
  apply shortRows m (by omega) _ a b ha hb
  have : m=4 ∨ m=5 ∨ m=6 ∨ m=7 ∨ m=8 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8

#print axioms medium
end TripleSearch.Frame
