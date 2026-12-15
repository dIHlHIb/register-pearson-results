import UniversalGram
namespace TripleSearch.Universal
open BlockError Coherent CorrelationKernel MarginRaw PatternBound Trace

/-- A zero-mass filter, specified by its successive partial sums
ending in zero. The initial artificial endpoint is zero as well. -/
def diff (g : Seq) : Seq := fun i => g (i+1)-g i
def signs (z : Seq) := ∀ i, z i=1 ∨ z i= -1

theorem signedEnergy (z : Seq) (h : signs z) (N : Nat) : energy z N=N := by
  have t : sq z=fun _ => 1 := by
    funext i
    rcases h i with e|e <;> rw [sq,e] <;> decide
  rw [energy,t,Carrier.flat,Int.mul_one]

theorem absProd (z g : Seq) (h : signs z) (N i : Nat) :
    mag (product z g N i) ≤ area g N := by
  have a (n : Nat) : mag (product z g n i)≤area g n := by
    induction n with
    | zero => simp [product,total,mag,area]
    | succ n ih =>
      change mag (product z g n i + g n*z (i+n))≤area g n + mag (g n)
      unfold mag at ih ⊢
      rcases h (i+n) with e|e <;> rw [e] <;> simp only [Int.mul_neg,Int.mul_one] <;>
        split at ih <;> split <;> split <;> omega
  exact a N

theorem difference (z g : Seq) (N i : Nat) (left0 : g 0=0) (right0 : g N=0) :
    row z (diff g) N i = product z (shift g 1) N i - product z (shift g 1) N (i+1) := by
  have e (n : Nat) : product z (shift g 1) n (i+1)+g 0*z i =
      product z g n i+g n*z (i+n) := by
    induction n with
    | zero => simp [product,total]
    | succ n ih =>
      change product z (shift g 1) n (i+1)+g (1+n)*z (i+1+n)+g 0*z i =
        product z g n i+g n*z (i+n)+g (n+1)*z (i+(n+1))
      rw [Nat.add_assoc,Nat.add_comm 1 n];omega
  have p := e N
  rw [left0,right0,Int.zero_mul,Int.zero_mul,Int.add_zero,Int.add_zero] at p
  rw [p]
  unfold row product diff
  simp only [Int.sub_mul,Carrier.sub]
  congr 1
  apply congrSum;intro j _
  simp only [shift,Nat.add_comm 1 j]

#print axioms signedEnergy
#print axioms absProd
#print axioms difference
end TripleSearch.Universal
