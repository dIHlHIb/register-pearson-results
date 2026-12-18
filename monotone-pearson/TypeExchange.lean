import TypeRounding
namespace TripleSearch.Frame
open BlockError Coherent CorrelationKernel
open Ledger MarginRaw PatternBound Trace
open Universal


/-- Rows index the allowed outputs, columns the positions of one
    source symbol. Uniform column sums follow by permuting positions.
    Arbitrary weights on individual occurrences are permitted. -/
theorem weightRows {m n : Nat} {a b : Int} (p : Nat → Seq) (w : Seq)
    (row : ∀ i, i<m → total n (p i)=a)
    (col : ∀ j, j<n → total m (fun i => p i j)=b) :
    (n:Int)*total m (fun i => Universal.inner (p i) w n)=
      ((m:Int)*a)*total n w := by
  have eq : (m:Int)*a=(n:Int)*b := by
    rw [←Carrier.flat,←Carrier.flat,←congrSum m _ _ row,PatternBound.swap]
    exact congrSum _ _ _ col
  unfold Universal.inner
  rw [eq,PatternBound.swap,Int.mul_assoc,←PatternBound.left n w b]
  congr 1
  apply congrSum;intro j h
  rw [Carrier.factor,col j h]

def hits (u : Seq) (a : Int) : Seq := fun i => if a≤u i then 1 else 0

/-- A fraction at least d/(L-a) must clear level a if the mean
    is at least a+d, and all rewards are at most L. -/
theorem countGood (u : Seq) (n : Nat) (a d L : Int)
    (high : (n:Int)*(a+d)≤total n u)
    (cap : ∀ i, i<n → u i≤L) :
    (n:Int)*d≤total n (hits u a)*(L-a) := by
  have s : total n u≤total n (fun i => a+hits u a i*(L-a)) := by
    apply mono;intro i h
    have := cap i h
    unfold hits;split <;> omega
  rw [Carrier.add,Carrier.flat,Carrier.factor] at s
  rw [Int.mul_add] at high
  omega

#print axioms weightRows
#print axioms countGood
end TripleSearch.Frame
