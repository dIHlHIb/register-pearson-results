import BulkPulse
namespace TripleSearch

namespace Trains
open Ledger Coherent BlockError CorrelationKernel

/-- Aperiodic autocorrelation. The sequence is zero after n. -/
def corr (x : Seq) (n d : Nat) := total n (fun i => x i*x (i+d))

def signs (x : Seq) (n : Nat) :=
  (∀ i, i<n → x i=1 ∨ x i= -1) ∧ (∀ i, n≤i → x i=0)

def pos (a b : Seq) (n : Nat) := cat n a b
def neg (a b : Seq) (n : Nat) := cat n a (fun i => -b i)

theorem right (n : Nat) (a b : Seq) (j : Nat) :
    pos a b n (n+j)=b j ∧ neg a b n (n+j)= -b j := by
  simp [pos,neg,cat,show ¬n+j<n by omega,show n+j-n=j by omega]

theorem concatenate (n : Nat) (a b : Seq) (ha : signs a n) (hb : signs b n) :
    signs (pos a b n) (n+n) ∧ signs (neg a b n) (n+n) := by
  constructor <;> constructor
  · intro i hi
    unfold pos cat
    split
    · exact ha.1 i (by omega)
    · exact hb.1 _ (by omega)
  · intro i hi
    rw [pos,cat,if_neg (by omega),hb.2 _ (by omega)]
  · intro i hi
    unfold neg cat
    split
    · exact ha.1 i (by omega)
    · have := hb.1 (i-n) (by omega)
      dsimp
      omega
  · intro i hi
    rw [neg,cat,if_neg (by omega),hb.2 _ (by omega)]
    simp

theorem recursion (n d : Nat) (a b : Seq) (ha : signs a n) :
    corr (pos a b n) (n+n) d+corr (neg a b n) (n+n) d =
    2*(corr a n d+corr b n d) := by
  let f := fun i => pos a b n i * pos a b n (i+d) + neg a b n i * neg a b n (i+d)
  have first : total n f=2*corr a n d := by
    unfold corr
    rw [←PatternBound.left]
    apply congrSum; intro i hi
    unfold f pos neg cat
    rw [if_pos hi,if_pos hi]
    by_cases h : i+d<n
    · rw [if_pos h,if_pos h]; omega
    · rw [if_neg h,if_neg h,ha.2 (i+d) (by omega),Int.mul_neg,Int.mul_zero]; omega
  have last : total n (fun i => f (n+i))=2*corr b n d := by
    unfold corr
    rw [←PatternBound.left]
    apply congrSum; intro i _
    unfold f
    rw [Nat.add_assoc, (right n a b i).1, (right n a b i).2,
        (right n a b (i+d)).1, (right n a b (i+d)).2, Int.neg_mul_neg]
    omega
  have e : total (n+n) f=corr (pos a b n) (n+n) d+corr (neg a b n) (n+n) d :=
    Carrier.add _ _ _
  rw [←e,splitSum,first,last,Int.mul_add]

theorem golay (k : Nat) :
    ∃ a b, signs a (2^k) ∧ signs b (2^k) ∧
      ∀ d, 0<d → corr a (2^k) d+corr b (2^k) d=0 := by
  induction k with
  | zero =>
    let s : Seq := fun i => if i=0 then 1 else 0
    have h : signs s 1 := by
      constructor
      · intro i hi; left; simp [s,show i=0 by omega]
      · intro i hi; simp [s,show i≠0 by omega]
    refine ⟨s,s,h,h,?_⟩
    intro d hd
    simp [corr,total,s,show d≠0 by omega]
  | succ k ih =>
    obtain ⟨a,b,ha,hb,e⟩ := ih
    rw [Nat.pow_succ,Nat.mul_two]
    obtain ⟨p,q⟩ := concatenate _ _ _ ha hb
    refine ⟨_,_,p,q,?_⟩
    intro d hd
    rw [recursion _ _ _ _ ha,e d hd,Int.mul_zero]

#print axioms right
#print axioms concatenate
#print axioms recursion
#print axioms golay
end Trains
end TripleSearch
