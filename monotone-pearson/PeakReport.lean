import PeakEdges
namespace TripleSearch

namespace Edges
open Bulk

def tailAt (x : Stream) (a : Nat) : Stream := fun i => x (a+i)
def flipAt (x : Stream) (a : Nat) : Stream := fun i => !(x (a+i))

/-- Both polarities of the forbidden windows imply the rule at any
offset. The first excluded index has six later sites still available. -/
theorem skip (n a : Nat) (x : Stream) (b : Bool)
    (left : allowed n (tailAt x a)) (right : allowed n (flipAt x a))
    (sixEq : ∀ i, i<6 → x (a+i)=b) (d : Nat) (h : d+6<n) :
    x (a+d)=b := by
  cases b with
  | false => exact propagate n _ left (fun j hj _ => sixEq j hj) d h
  | true =>
    have p := propagate n _ right (by
      intro i hi _
      simp [flipAt,sixEq i hi]) d h
    simpa [flipAt] using p

/-- Using run lengths, read at most five samples of every short run,
then six samples of the first long run and at most six final probes. -/
def probes : List Nat → Nat
  | [] => 0
  | n::ns => if n<6 then n+probes ns else 12

theorem runCharge (rs : List Nat) : probes rs≤5*(rs.length-1)+12 := by
  induction rs with
  | nil => simp [probes]
  | cons r rs ih =>
    rw [probes,List.length_cons]
    split
    · cases rs with
      | nil => simp [probes];omega
      | cons => rw [List.length_cons] at ih ⊢;omega
    omega

theorem reporting (rs : List Nat) (I : Nat) (runs : rs.length≤2*I+1) :
    probes rs≤10*I+12 := by
  have := runCharge rs
  omega

#print axioms skip
#print axioms runCharge
#print axioms reporting
end Edges
end TripleSearch
