import JointTiles
namespace TripleSearch.Joint
open BlockError Coherent CorrelationKernel MarginRaw PatternBound Trace

def responseAt (i t : Nat) :=
  if t≤i then totalScore (i-t) false else totalScore (t-i) true

theorem point (i t : Nat) : responseAt i t=if i=t then 178 else 0 := by
  unfold responseAt
  split <;> rw [cancel] <;> split <;> split <;> first | rfl | omega

def centers (l : List Nat) := l.Pairwise (fun i j => i+12≤j)

theorem spike (l : List Nat) (ok : centers l) (i : Nat) :
    (l.map (responseAt i)).sum = if i∈l then 178 else 0 := by
  induction l with
  | nil => simp
  | cons t l ih =>
    obtain ⟨h,s⟩ := List.pairwise_cons.mp ok
    have nt : t∉l := by
      intro a
      have := h t a
      omega
    rw [List.map_cons,List.sum_cons,point,ih s]
    by_cases e : i=t
    · subst t;simp [nt]
    simp [e]

def level (l : List Nat) (i : Nat) :=
  32*(4*(l.map (responseAt i)).sum)-11392

theorem exactReply (l : List Nat) (ok : centers l) (i : Nat) :
    level l i = if i∈l then 11392 else -11392 := by
  rw [level,spike l ok]
  split <;> decide

def bill := 8*32*32*totalEnergy+2*11392

theorem price (l : List Nat) (ok : centers l) (i : Nat) :
    bill=9410816 ∧
    4006949*(2*(level l i*level l i))=1013888*(109*bill) ∧
    253*(109*bill)<1000*(2*(level l i*level l i)) := by
  rw [exactReply l ok,bill,shapes.1]
  split <;> decide

#print axioms point
#print axioms spike
#print axioms exactReply
#print axioms price
end TripleSearch.Joint
