import ReverseStep
namespace TripleSearch.Frame
open BlockError Coherent CorrelationKernel
open Ledger MarginRaw PatternBound Trace
open Universal


def regular (l : List Node) (D a : Int) :=
  0<weight l ∧ moment l=a*weight l ∧ ∀ p∈l, p.ok D

theorem preserve (D a k L : Int) (l : List Node) (h : ∀ p∈l, p.ok D)
    (pos : 0<D) (u : a≤D) (v : -D≤a) (g : 0≤D+a+k) (j : a+k≤D)
    (s : 4*L≤D*D) (t : 0≤L) :
    ∀ p∈advance D a k L l, p.ok D := by
  induction l with
  | nil => simp [advance]
  | cons p l ih =>
    obtain ⟨x,y⟩ := safePair D a k L p (h _ (by simp)) pos u v g j s t
    intro q e
    simp only [advance,List.mem_cons] at e
    rcases e with rfl|rfl|e
    · exact x
    · exact y
    exact ih (fun _ m => h _ (by simp [m])) _ e

/-- The total is independent of the arriving bit. The posterior
    first moment gives its prescribed successor state. The signed child
    mass gives the complete local output law. -/
theorem advanceLaw (D a k L c : Int) (l : List Node) (h : regular l D a)
    (pos : 0<D) (u : a<D) (v : -D<a) (g : 0≤D+a+k) (j : a+k≤D)
    (s : 4*L≤D*D) (t : 0≤L) (link : k*L=(D*D-a*a)*c) :
    let r := advance D a k L l
    regular r D c ∧ weight r=branch D a*weight l ∧
    D*side D a k L l=(a+k)*weight r := by
  intro r
  obtain ⟨x,y,z⟩ := allBills D a k L l
  rw [h.2.1,Int.sub_self,Int.mul_zero,Int.add_zero] at x z
  have e : 0<D*D-a*a := by
    have p := Int.mul_pos (show 0<D-a by omega) (show 0<D+a by omega)
    rw [Int.sub_mul,Int.mul_add,Int.mul_add,Int.mul_comm a D] at p;omega
  have r0 := Int.mul_pos (Int.mul_pos (by decide : (0:Int)<2) pos) e
  refine ⟨⟨?_,?_,preserve _ _ _ _ l h.2.2 pos (by omega) (by omega) g j s t⟩,x,?_⟩
  · unfold r;rw [x];exact Int.mul_pos r0 h.1
  · unfold r;rw [y,x,Int.mul_assoc (2*D) k L,link];unfold branch;ac_rfl
  unfold r;rw [z,x];unfold branch;ac_rfl

#print axioms advanceLaw
end TripleSearch.Frame
