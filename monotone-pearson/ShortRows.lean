import ShortBill
import ConeData
namespace TripleSearch.Frame
open BlockError Coherent CorrelationKernel
open Ledger MarginRaw PatternBound Trace
open Universal


def signPairs : Vec → List Point
  | [] => [(0,0)]
  | z::t =>
    let l := signPairs t
    l.map (fun p => (p.1+1,p.2+z)) ++ l.map (fun p => (p.1-1,p.2-z))

def sample (m : Nat) : List Point :=
  (signPairs (centeredLine m)).map fun p => (mag p.1,mag p.2)

def lineCost (m : Nat) := ((centeredLine m).map fun x => x*x).sum

def uniquePairs : List Point → List Point
  | [] => []
  | p::l =>
    let v := uniquePairs l
    if p∈v then v else p::v

theorem uniqueMem (l : List Point) (p : Point) : p∈uniquePairs l ↔ p∈l := by
  induction l with
  | nil => simp [uniquePairs]
  | cons q l ih =>
    rw [uniquePairs,List.mem_cons]
    by_cases h : q∈uniquePairs l
    · rw [if_pos h]
      constructor
      · exact fun j => Or.inr (ih.mp j)
      intro j
      rcases j with a|a
      · rwa [a]
      exact ih.mpr a
    rw [if_neg h,List.mem_cons,ih]

def inspectRows (m : Nat) :=
  (Base::uniquePairs (sample m)).all (fun r => decide (restricted (sample m) m (lineCost m) (2^m) r))
    && decide (0<lineCost m)

theorem shortRows (m : Nat) (pos : 0<m) (h : inspectRows m=true) (a b : Int)
    (ha : 0≤a) (hb : 0≤b) :
    1000000*(support (sample m) a b*support (sample m) a b)≤
      targetSq m*((2:Int)^m*2^m)*(m*(a*a)+lineCost m*(b*b)) := by
  simp only [inspectRows,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  apply shortBudget _ _ _ _ _ _ (by omega) h.2 ha hb
  · intro p v
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp v
    exact ⟨nn _,nn _⟩
  intro r u
  apply h.1
  simpa only [List.mem_cons,uniqueMem] using u

#print axioms shortRows
end TripleSearch.Frame
