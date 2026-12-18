import MotifSum
namespace TripleSearch.Frame
open BlockError Coherent CorrelationKernel
open Ledger MarginRaw PatternBound Trace
open Universal


def auto : Vec → Vec
  | [] => []
  | a::x => add (mul a (a::mul 2 x)) (auto x)

variable {f g : Seq} {n : Nat}

theorem decompose (x : Vec) (a : Int) (f g : Seq) (i : Nat) :
    2*(tapSum (a::x) f i*tapSum (a::x) g i) =
      a*(f i*tapSum (a::mul 2 x) g i+tapSum (a::mul 2 x) f i*g i)+
      2*(tapSum x f (i+1)*tapSum x g (i+1)) := by
  simp only [tapSum,scalar,Int.mul_add,Int.add_mul,Int.mul_assoc,
    Int.mul_left_comm (f i) a,Int.mul_left_comm (tapSum x f (i+1)) a,
    Int.mul_left_comm (f i) 2,Int.mul_left_comm a 2]
  omega

theorem autoEq (c : Vec) (h : PeriodicAt n f) (u : PeriodicAt n g) :
    kernel (auto c) f g n=2*Universal.inner (tapSum c f) (tapSum c g) n := by
  induction c with
  | nil =>
    simp only [auto,kernel,tapSum,zero,Universal.inner,Int.mul_zero,Int.zero_mul,Int.add_zero,
      Carrier.flat]
  | cons a x ih =>
    have p : PeriodicAt n (fun i => tapSum x f i*tapSum x g i) := by
      intro i;dsimp only;rw [cyclicTap h,cyclicTap u]
    rw [auto,sumK,scaleK,ih]
    unfold kernel Universal.inner
    rw [←roll p 1]
    simp only [←PatternBound.left]
    rw [←Carrier.add];apply congrSum;intro i _
    exact (decompose x a f g i).symm

def Identity (c : Vec) (D : Int) := ∃ r : Vec, c=D::r ∧ ∀ a∈r, a=0

theorem delta (x : Vec) (D : Int) (v : Identity x D) (f g : Seq) (n : Nat) :
    kernel x f g n=2*(D*Universal.inner f g n) := by
  obtain ⟨r,rfl,a⟩ := v
  have z (r : Vec) (w : ∀ a∈r, a=0) (u : Seq) (i : Nat) : tapSum r u i=0 := by
    induction r generalizing i with
    | nil => rfl
    | cons d c ih =>
      simp only [tapSum,w d (by simp),ih (fun _ l => w _ (by simp [l])),Int.zero_mul,Int.add_zero]
  unfold kernel Universal.inner
  rw [←PatternBound.left,←PatternBound.left]
  apply congrSum;intro i _
  simp only [tapSum,z r a,Int.add_zero,Int.mul_assoc,Int.mul_left_comm (f i) D];omega


#print axioms autoEq
#print axioms delta
end TripleSearch.Frame
