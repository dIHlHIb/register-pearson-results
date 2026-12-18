import MomentCheck
namespace TripleSearch.Frame
open BlockError Coherent CorrelationKernel
open Ledger MarginRaw PatternBound Trace
open Universal


/-- Rows of the subset polynomial product, indexed by the number
    of selected sites, with the exponent recording their index sum. -/
def subsetRows : Nat → List Vec
  | 0 => [[1]]
  | m+1 =>
    let t := subsetRows m
    List.zipWith add (t++[[]]) ([]::t.map (fun c => List.replicate m 0++c))

def grouped (n : Nat) : List Point :=
  ((subsetRows n).zipIdx).flatMap fun (r,k) =>
    (r.zipIdx.filter fun (v,_) => 0<v).map fun (v,i) =>
      (mag ((2*(k:Int)-n)*v),mag ((4*(i:Int)+2*(1-(n:Int))*k)*v))

def checkMiddle (m : Nat) :=
  let t := grouped m
  (Base::t).all (fun r => decide (restricted t m (lineCost m) (2^m) r))
    && decide (0<lineCost m)

def allMiddle := (List.range 11).all (fun i => checkMiddle (9+i))

theorem middleSupport (h : allMiddle=true) (m : Nat) (x : 9≤m) (y : m≤19)
    (a b : Int) (p : 0≤a) (q : 0≤b) :
    1000000*(support (grouped m) a b*support (grouped m) a b)≤
      827^2*((2:Int)^m*2^m)*(m*(a*a)+lineCost m*(b*b)) := by
  have w := List.all_eq_true.mp h (m-9) (List.mem_range.mpr (by omega))
  rw [show 9+(m-9)=m by omega] at w
  simp only [checkMiddle,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at w
  have r : targetSq m=827^2 := by unfold targetSq;rw [if_neg (by omega)]
  rw [←r]
  apply shortBudget _ _ _ _ _ _ (by omega) w.2 p q _ w.1
  intro f g
  obtain ⟨⟨t,i⟩,_,j⟩ := List.mem_flatMap.mp g
  obtain ⟨⟨u,v⟩,_,rfl⟩ := List.mem_map.mp j
  exact ⟨nn _,nn _⟩

#print axioms middleSupport
end TripleSearch.Frame
