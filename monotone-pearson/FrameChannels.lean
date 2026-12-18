import FrameIdentity
namespace TripleSearch.Frame
open BlockError Coherent CorrelationKernel
open Ledger MarginRaw PatternBound Trace
open Universal


variable {f z x : Seq} {n : Nat} {s p : Int}

def pairFilter (s : Int) (z : Seq) : Seq := fun i => z i+s*z (i+1)
def gapFilter (z : Seq) : Seq := fun i => z i-z (i+2)
def channel (s : Int) (f : Seq) : Seq := fun i => f i+2*s*f (i+1)+f (i+2)

def entry (p : Nat) (x : Seq) : Seq := fun i => if i%2=p then x i else 0
theorem adjoint (h : PeriodicAt n f) (g : PeriodicAt n z)
    (b : s=1 ∨ s= -1) (p : Nat)
    (pair : ∀ i, z (i+2)=s*entry p x (i+1)+entry p x i)
    (period : PeriodicAt n (entry p x)) :
    Universal.inner f (pairFilter s z) n =
    Universal.inner (channel s f) (entry p x) n := by
  let a := entry p x
  have p1 : PeriodicAt n (fun i => f i*(z i+s*z (i+1))) := by
    intro i;dsimp only
    rw [h,g,show i+n+1=i+1+n by omega,g]
  have p2 : PeriodicAt n (fun i => f i*a i) := by
    intro i;dsimp only;rw [h];unfold a;rw [period]
  have p3 : PeriodicAt n (fun i => f (i+1)*a i) := by
    intro i;dsimp only;rw [show i+n+1=i+1+n by omega,h];unfold a;rw [period]
  have localEq (i : Nat) :
      f (i+2)*(z (i+2)+s*z (i+2+1))=
      f (i+2)*a i+2*s*(f (i+1+1)*a (i+1))+f (i+2)*a (i+2) := by
    rw [show i+2+1=i+1+2 by omega,pair,pair]
    unfold a
    rcases b with rfl|rfl <;>
      simp only [Int.one_mul,Int.neg_mul,Int.add_mul,Int.mul_add,Int.mul_neg,
        Int.neg_neg,Int.mul_one,Int.one_mul,show i+1+1=i+2 by omega] <;> omega
  unfold Universal.inner pairFilter channel
  rw [←roll p1 2]
  simp only [localEq,Carrier.add,PatternBound.left,roll p2 2,roll p3 1]
  simp only [Int.add_mul,Int.mul_assoc,Carrier.add,PatternBound.left]
  unfold a
  omega

theorem gapAdjoint (h : PeriodicAt n f) (g : PeriodicAt n z) :
    Universal.inner f (gapFilter z) n =
    Universal.inner (skipDiff f) (fun i => z (i+2)) n := by
  have p : PeriodicAt n (fun i => f i*z i) := by intro i;dsimp only;rw [h,g]
  simp only [Universal.inner,gapFilter,skipDiff,Int.mul_sub,Int.sub_mul,Carrier.sub,roll p 2]


#print axioms adjoint
#print axioms gapAdjoint
end TripleSearch.Frame
