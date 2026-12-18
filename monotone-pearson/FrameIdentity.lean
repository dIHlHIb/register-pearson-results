import UniversalCommon
namespace TripleSearch.Frame
open BlockError Coherent CorrelationKernel
open Ledger MarginRaw PatternBound Trace
open Universal


def plus (f : Seq) : Seq := fun i => f i+2*f (i+1)+f (i+2)
def minus (f : Seq) : Seq := fun i => f i-2*f (i+1)+f (i+2)
def skipDiff (f : Seq) : Seq := fun i => f (i+2)-f i

theorem triad (a b c x y z : Int) :
    (a+2*b+c)*(x+2*y+z)+(a-2*b+c)*(x-2*y+z)+2*((c-a)*(z-x))=
      4*(a*x)+8*(b*y)+4*(c*z) := by
  simp only [Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,
    Int.mul_assoc,Int.mul_left_comm a 2,Int.mul_left_comm b 2,Int.mul_left_comm c 2]
  omega

def PeriodicAt (n : Nat) (f : Seq) := ∀ i, f (i+n)=f i

theorem roll {n : Nat} {f : Seq} (h : PeriodicAt n f) (d : Nat) :
    total n (fun i => f (i+d))=total n f := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have p := PatternBound.slide n d f
    rw [h d] at p
    have q : total n (shift f (d+1))=total n (shift f d) := by omega
    have a (l : Nat) : shift f l=fun i => f (i+l) := by
      funext i;rw [shift,Nat.add_comm l]
    rw [a,a,ih] at q;exact q

theorem identity {n : Nat} {f g : Seq} (h : PeriodicAt n f) (k : PeriodicAt n g) :
    Universal.inner (plus f) (plus g) n + Universal.inner (minus f) (minus g) n +
      2*Universal.inner (skipDiff f) (skipDiff g) n = 16*Universal.inner f g n := by
  have p : PeriodicAt n (fun i => f i*g i) := by intro i;dsimp only;rw [h i,k i]
  unfold Universal.inner plus minus skipDiff
  rw [←PatternBound.left,←Carrier.add,←Carrier.add]
  simp only [triad,Carrier.add,PatternBound.left,roll p 1,roll p 2]
  omega

theorem tight {n : Nat} {g : Seq} (h : PeriodicAt n g) (z : signs g) :
    energy (plus g) n + energy (minus g) n + 2*energy (skipDiff g) n = 16*(n:Int) := by
  have := identity h h
  rw [←signedEnergy g z n];exact this


#print axioms identity
#print axioms tight
end TripleSearch.Frame
