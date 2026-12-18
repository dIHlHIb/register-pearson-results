import MotifPattern
namespace TripleSearch.Frame
open BlockError Coherent CorrelationKernel
open Ledger MarginRaw PatternBound Trace
open Universal


structure Test where
  response : Int
  norm : Int
  variance : Int

def tallies : List Test → Test
  | [] => ⟨0,0,0⟩
  | a::v =>
      let b := tallies v
      ⟨a.response+b.response,a.norm+b.norm,a.variance+b.variance⟩

def priced (q : Int) (t : Test) :=
  0≤t.norm ∧ 0≤t.variance ∧ q*(t.response*t.response)≤t.norm*t.variance

theorem sumPrices {q : Int} (p : 0<q) (d : List Test) (h : ∀ a∈d, priced q a) :
    priced q (tallies d) := by
  induction d with
  | nil => simp [priced,tallies]
  | cons a d ih =>
    obtain ⟨u,v,r⟩ := h a (by simp)
    obtain ⟨w,z,k⟩ := ih (fun _ t => h _ (by simp [t]))
    exact ⟨Int.add_nonneg u w,Int.add_nonneg v z,Lag.glue _ _ _ _ _ _ _ p u w v z r k⟩

theorem viable {q : Int} (p : 0<q) (d : List Test)
    (h : ∀ a∈d, 0≤a.norm ∧ 0≤a.variance)
    (g : (tallies d).norm*(tallies d).variance <
      q*((tallies d).response*(tallies d).response)) :
    ∃ a∈d, a.norm*a.variance<q*(a.response*a.response) := by
  apply Classical.byContradiction;intro none
  have s := sumPrices p d (fun a m =>
    ⟨(h a m).1,(h a m).2,Int.le_of_not_gt (fun e => none ⟨a,m,e⟩)⟩)
  exact Int.not_le_of_gt g s.2.2


#print axioms viable
end TripleSearch.Frame
