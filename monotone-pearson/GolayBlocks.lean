import GolayTrain
namespace TripleSearch

namespace Trains
open Ledger Coherent BlockError CorrelationKernel

def expand (p : Nat) (s f : Seq) : Seq := fun i => s (i/p)*f (i%p)
def slide (p d : Nat) (f g : Seq) :=
  total p (fun j => if j+d<p then f j*g (j+d) else 0)

theorem partition (n p : Nat) (f : Seq) :
    total (n*p) f=total p (fun j => total n (fun i => f (p*i+j))) := by
  rw [←PatternBound.swap n p (fun i j => f (p*i+j))]
  induction n with
  | zero => simp [total]
  | succ n ih => rw [Nat.succ_mul,splitSum,total.eq_2 _ n,ih,Nat.mul_comm n p]

theorem indexing (p : Nat) (hp : 0<p) (s f : Seq) (i j : Nat) :
    expand p s f (p*i+j)=s (i+j/p)*f (j%p) := by
  unfold expand
  rw [Nat.add_comm,Nat.add_mul_div_left _ _ hp,Nat.add_comm (j/p)]
  simp [Nat.add_mod]

def inner (n d : Nat) (u v : Seq) := total n (fun i => u i*v (i+d))

theorem component (n p d j : Nat) (hp : 0<p) (hj : j<p) (s f g : Seq) :
    total n (fun i => expand p s f (p*i+j)*expand p s g (p*i+j+d)) =
      f j*g ((j+d)%p)*corr s n ((j+d)/p) := by
  rw [corr,←PatternBound.left]
  apply congrSum; intro i _
  rw [Nat.add_assoc,indexing _ hp,indexing _ hp,Nat.div_eq_of_lt hj,
    Nat.mod_eq_of_lt hj,Nat.add_zero]
  ac_rfl

theorem self (s : Seq) (n : Nat) (hs : signs s n) : corr s n 0=n := by
  have e : corr s n 0=total n (fun _ => 1) := by
    apply congrSum
    intro i hi
    rcases hs.1 i hi with h|h <;> simp [h]
  rw [e,Carrier.flat,Int.mul_one]

theorem paired (n p d : Nat) (hp : 0<p) (a b f g : Seq)
    (ha : signs a n) (hb : signs b n)
    (pair : ∀ i, 0<i → corr a n i+corr b n i=0) :
    inner (n*p) d (expand p a f) (expand p a g)+
    inner (n*p) d (expand p b f) (expand p b g) =
    (2*n)*slide p d f g := by
  unfold inner slide
  rw [partition,partition n p (fun i => expand p b f i*expand p b g (i+d)),
      ←Carrier.add,←PatternBound.left]
  apply congrSum; intro j hj
  rw [component _ _ _ _ hp hj,component _ _ _ _ hp hj,←Int.mul_add]
  by_cases h : j+d<p
  · rw [if_pos h,Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h,self _ _ ha,self _ _ hb,
      show (n:Int)+n=2*n by omega,Int.mul_comm]
  · rw [if_neg h,pair _ (Nat.div_pos (by omega) hp),Int.mul_zero,Int.mul_zero]

/-- Two binary trains with opposite template signs contribute as
one signed train. Both text fields are zero outside the train. -/
theorem balanced (n d : Nat) (yes no f g : Seq) (eq : ∀ i, yes i-no i=g i) :
    inner n d f yes+inner n d (fun i => -f i) no=inner n d f g ∧
    inner n d yes f+inner n d no (fun i => -f i)=inner n d g f := by
  constructor
  · unfold inner
    rw [←Carrier.add]
    apply congrSum; intro i _
    rw [←eq,Int.mul_sub,Int.neg_mul]; omega
  · unfold inner
    rw [←Carrier.add]
    apply congrSum; intro i _
    rw [←eq,Int.sub_mul,Int.mul_neg]; omega

#print axioms partition
#print axioms indexing
#print axioms component
#print axioms self
#print axioms paired
#print axioms balanced
end Trains
end TripleSearch
