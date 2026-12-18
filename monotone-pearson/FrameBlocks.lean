import FrameChannels
namespace TripleSearch.Frame
open BlockError Coherent CorrelationKernel
open Ledger MarginRaw PatternBound Trace
open Universal


variable {x f : Seq} {n p : Nat} {s : Int}
theorem parityPeriod (h : PeriodicAt n x) (even : n%2=0) (p : Nat) :
    PeriodicAt n (entry p x) := by
  intro i
  unfold entry;rw [h,show (i+n)%2=i%2 by omega]

def arrange (n p : Nat) (s : Int) (x : Seq) : Seq :=
  fun i => s*entry p x (i+n-1)+entry p x (i+n-2)

theorem arrangeWorks (h : PeriodicAt n x) (even : n%2=0) (pos : 0<n)
    (a : p<2) (kind : s=1 ∨ s= -1) (sign : signs x) (v : PeriodicAt n f) :
    signs (arrange n p s x) ∧
      Universal.inner f (pairFilter s (arrange n p s x)) n =
      Universal.inner (channel s f) (entry p x) n := by
  have b := parityPeriod h even p
  have g : PeriodicAt n (arrange n p s x) := by
    intro i;rw [arrange,arrange,show i+n+n-1=i+n-1+n by omega,
      show i+n+n-2=i+n-2+n by omega,b,b]
  constructor
  · intro i
    unfold arrange entry
    rcases kind with rfl|rfl <;>
     rcases sign (i+n-1) with u|u <;> rcases sign (i+n-2) with w|w <;>
      simp only [u,w,Int.one_mul,Int.neg_mul] <;>
       split <;> split <;> omega
  apply adjoint v g kind p _ b
  intro i
  rw [arrange,show i+2+n-1=i+1+n by omega,show i+2+n-2=i+n by omega,b,b]

theorem arrangeGap (h : PeriodicAt n x) (even : n%2=0) (pos : 0<n)
    (sign : signs x) (v : PeriodicAt n f) :
    ∃ z, signs z ∧ Universal.inner f (gapFilter z) n = Universal.inner (skipDiff f) x n := by
  let z := fun i => x (i+n-2)
  have e : PeriodicAt n z := by
    intro i;unfold z;rw [show i+n+n-2=i+n-2+n by omega,h]
  have a : (fun i => z (i+2))=x := by
    funext i;unfold z;rw [show i+2+n-2=i+n by omega,h]
  exact ⟨z,fun i => sign _,by rw [gapAdjoint v e,a]⟩


#print axioms arrangeWorks
#print axioms arrangeGap
end TripleSearch.Frame
