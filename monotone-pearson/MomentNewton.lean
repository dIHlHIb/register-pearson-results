import MomentMajorant
import ReverseSeries
namespace TripleSearch.Frame
open BlockError Coherent CorrelationKernel
open Ledger MarginRaw PatternBound Trace
open Universal


def increment (f : Seq) : Seq := fun i => f (i+1)-f i

def iterated : Nat → Seq → Seq
  | 0,f => f
  | k+1,f => iterated k (increment f)

/-- A sequence with terminating forward differences is nonnegative
    from its base point on if all initial differences are nonnegative. -/
theorem extrapolate (k : Nat) (f : Seq)
    (base : ∀ j, j<k → 0≤iterated j f 0)
    (zero : ∀ i, iterated k f i=0) (n : Nat) : 0≤f n := by
  induction k generalizing f n with
  | zero => have h : f n=0 := zero n;omega
  | succ k ih =>
    have s (i : Nat) : 0≤increment f i :=
      ih (increment f) (fun j p => base (j+1) (by omega)) zero i
    induction n with
    | zero => exact base 0 (by omega)
    | succ n h => have q := s n;unfold increment at q;omega

def differences : Vec → Vec
  | a::b::l => (b-a)::differences (b::l)
  | _ => []

def samples (f : Seq) (n : Nat) : Vec := (List.range n).map f

theorem increments (f : Seq) (n : Nat) :
    differences (samples f (n+1))=samples (increment f) n := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    have turn (g : Seq) (m : Nat) :
        samples g (m+1)=g 0::samples (fun i => g (i+1)) m := by
      unfold samples
      rw [List.range_succ_eq_map,List.map_cons,List.map_map];rfl
    rw [turn,turn (fun i => f (i+1)),turn (increment f),differences]
    have t := ih (fun i => f (i+1))
    rw [turn] at t
    rw [t]
    rfl


#print axioms extrapolate
#print axioms increments
end TripleSearch.Frame
