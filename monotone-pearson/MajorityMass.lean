import MajorityScore
namespace TripleSearch.Frame
open BlockError Coherent CorrelationKernel
open Ledger MarginRaw PatternBound Trace
open Universal


def mult (w : Nat) (b : Bool) :=
  if b then positiveCount w else 1000-positiveCount w

/-- End-state counts on six bits after a prescribed output string.
    The predecessor states of j are j/2 and j/2+32. -/
abbrev Counts := Array Nat

def newMass (a : Counts) (b : Bool) : Counts :=
  ((List.range 64).map fun j =>
    a[j/2]?.getD 0 * mult j b + a[j/2+32]?.getD 0 * mult (j+64) b).toArray

def outputRows : Nat → List Counts
  | 0 => [Array.replicate 64 1]
  | n+1 => (outputRows n).flatMap fun a => [newMass a false,newMass a true]

def frequencies (n : Nat) : List Nat :=
  (outputRows n).map fun a => a.toList.sum

theorem complementary (w : Nat) (h : w<128) : mult w true + mult w false=1000 := by
  have z := flipBounds w (List.mem_range.mpr h)
  simp [mult];omega

theorem branchTotal (a : Counts) (j : Nat) (s : j<64) :
    (newMass a true)[j]?.getD 0 + (newMass a false)[j]?.getD 0 =
      1000*(a[j/2]?.getD 0+a[j/2+32]?.getD 0) := by
  have p : j<(List.range 64).length := by simpa using s
  simp only [newMass,List.getElem?_toArray,List.getElem?_map,
    List.getElem?_eq_getElem p,List.getElem_range,Option.map,Option.getD_some]
  have k (i v : Nat) (q : i<128) : v*mult i true+v*mult i false=1000*v := by
    rw [←Nat.mul_add,complementary i q,Nat.mul_comm]
  have x := k j (a[j/2]?.getD 0) (by omega)
  have y := k (j+64) (a[j/2+32]?.getD 0) (by omega)
  rw [Nat.mul_add];omega


#print axioms complementary
#print axioms branchTotal
end TripleSearch.Frame
