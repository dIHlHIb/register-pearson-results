import GameNoise
namespace TripleSearch.Frame
open BlockError Coherent CorrelationKernel
open Ledger MarginRaw PatternBound Trace
open Universal


def crossTerm (a b z : Seq) (i j : Nat) :=
  (z i-z j)*(a i*b j-b i*a j)

theorem ratioSum (a b z : Seq) (n : Nat) :
    total n (fun i => total n (crossTerm a b z i))=
    2*(Universal.inner z a n*total n b-Universal.inner z b n*total n a) := by
  have eq : ∀ i, total n (crossTerm a b z i)=
      z i*a i*total n b-z i*b i*total n a -
        (a i*Universal.inner z b n-b i*Universal.inner z a n) := by
    intro i
    unfold Universal.inner
    rw [←PatternBound.left,←PatternBound.left,←PatternBound.left,←PatternBound.left,
      ←Carrier.sub,←Carrier.sub,←Carrier.sub]
    apply congrSum;intro j _
    unfold crossTerm
    simp only [Int.sub_mul,Int.mul_sub,Int.mul_assoc,Int.mul_left_comm (z j) (a i),
      Int.mul_left_comm (z j) (b i)]
    omega
  simp only [eq,Universal.inner,Carrier.sub,Carrier.factor]
  rw [Int.mul_comm (total n a),Int.mul_comm (total n b)];omega

/-- Finite power-series comparison. The order hypotheses can be
    discharged term by term before taking any limit. -/
theorem strictRatio (a b z : Seq) (n : Nat) (h : 2≤n)
    (dec : ∀ i j, i<j → j<n → z j≤z i)
    (order : ∀ i j, i<j → j<n → b i*a j≤a i*b j)
    (d : z 1<z 0) (s : b 0*a 1<a 0*b 1) :
    Universal.inner z b n*total n a<Universal.inner z a n*total n b := by
  have pos (i j) (u : i<n) (v : j<n) : 0≤crossTerm a b z i j := by
    unfold crossTerm
    by_cases p : i<j
    · exact Int.mul_nonneg (Int.sub_nonneg_of_le (dec _ _ p v))
        (Int.sub_nonneg_of_le (order _ _ p v))
    by_cases e : i=j
    · subst i;rw [Int.sub_self,Int.zero_mul];omega
    rw [Int.mul_comm (a i),Int.mul_comm (b i),
      show z i-z j= -(z j-z i) by omega,
      show b j*a i-a j*b i= -(a j*b i-b j*a i) by omega, Int.neg_mul,Int.mul_neg,Int.neg_neg]
    exact Int.mul_nonneg (Int.sub_nonneg_of_le (dec j i (by omega) u))
      (Int.sub_nonneg_of_le (order j i (by omega) u))
  have q : 0<crossTerm a b z 0 1 := Int.mul_pos (by omega) (by omega)
  have e := mono n (fun i => if i=0 then (1:Int) else 0)
    (fun i => total n (crossTerm a b z i)) (by
      intro i t;dsimp only
      split
      next u =>
        subst i
        rw [←deltaSum (1:Int) (show 1<n by omega)]
        apply mono;intro j v
        dsimp only;split
        next r => subst j;omega
        exact pos _ _ t v
      exact nonneg _ _ (fun j v => pos i j t v))
  rw [deltaSum _ (by omega),ratioSum] at e
  omega

#print axioms strictRatio
end TripleSearch.Frame
