import TypeExchange
namespace TripleSearch.Frame
open BlockError Coherent CorrelationKernel
open Ledger MarginRaw PatternBound Trace
open Universal


def voting (A U : Seq) : Seq := fun i => if U i<A i then -1 else 1
def variation (n : Nat) (A U : Seq) := total n (fun i => mag (U i-A i))

theorem centeredTest (n : Nat) (A U : Seq) (t : Int)
    (a : total n A=t) (b : total n U=t) (p : ∀ i, i<n → 0≤A i) :
    ∃ g : Seq, (∀ i, -(2*t)≤g i ∧ g i≤2*t) ∧
      Universal.inner A g n=0 ∧ Universal.inner U g n=t*variation n A U := by
  let h := voting A U
  let z := Universal.inner A h n
  let g : Seq := fun i => h i*t-z
  have pos : 0≤t := a ▸ nonneg _ _ p
  have w : -t≤z ∧ z≤t := by
    have x := mono n (fun i => (-1)*A i) (fun i => A i*h i) (by
      intro i q;have := p i q;dsimp only;unfold h voting;split <;> simp <;> omega)
    have y := mono n (fun i => A i*h i) A (by
      intro i q;have := p i q;dsimp only;unfold h voting;split <;> simp <;> omega)
    rw [PatternBound.left,a,Int.neg_mul,Int.one_mul] at x
    rw [a] at y;exact ⟨x,y⟩
  have eq (f : Seq) : Universal.inner f g n =
      Universal.inner f h n*t-total n f*z := by
    unfold Universal.inner g
    simp only [Int.mul_sub,←Int.mul_assoc,Carrier.sub,Carrier.factor]
  have d : Universal.inner U h n-Universal.inner A h n=variation n A U := by
    unfold Universal.inner variation
    rw [←Carrier.sub];apply congrSum;intro i _
    unfold h voting mag;split <;> split <;> simp only [Int.mul_neg,Int.mul_one] <;> omega
  refine ⟨g,?_,?_,?_⟩
  · intro i;unfold g h voting;split <;> simp <;> omega
  · rw [eq,a,Int.mul_comm];unfold z;omega
  rw [eq,b,←d,Int.mul_sub,Int.mul_comm (Universal.inner U h n)]


#print axioms centeredTest
end TripleSearch.Frame
