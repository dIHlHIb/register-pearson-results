import TraceWeight
namespace TripleSearch.Trace
open BlockError Coherent CorrelationKernel

open PatternBound MarginRaw Ledger
theorem splitProduct (x y : Seq) (n m i : Nat) :
    product x y (n+m) i=product x y n i+product (shift x n) (shift y n) m i := by
  unfold product
  rw [splitSum]
  congr 1
  apply congrSum
  intro j _
  simp only [shift,Nat.add_assoc,Nat.add_left_comm n i]

theorem triangle (x y : Seq) (n m i : Nat) (s l : Nat → Nat) :
    jump x y (n+m) s l i≤jump x y n s l i+jump (shift x n) (shift y n) m s l i := by
  unfold jump
  rw [splitProduct,splitProduct]
  unfold mag
  split <;> split <;> split <;> omega

theorem empty (x y : Seq) (s l : Nat → Nat) (j : Nat) : weigh j (jump x y 0 s l)=0 := by
  have h (z : Seq) (j : Nat) (zero : ∀ i, z i=0) : weigh j z=0 := by
    induction j generalizing z with
    | zero => exact zero 0
    | succ j ih => rw [weigh,zero,ih _ (fun i => zero _),Int.mul_zero,Int.add_zero]
  exact h _ _ (by intro i; simp [jump,product,total,mag])

/-- The two starting positions are independently selectable at every scale.
Taking an attaining pair at each scale gives the finite modulus bound. -/
theorem necessity {y : Seq} {n k : Nat} (ap : AP y n k) (x : Seq) (bin : binary x)
    (j : Nat) (s l : Nat → Nat) (within : ∀ i, l i≤4^i) :
    let r := weigh j (jump x y n s l)
    r*r≤(k:Int)*(((2:Int)^j*2^j)*36*total n (sq y)) := by
  let c := ((2:Int)^j*2^j)*36
  have cp : 0≤c := Int.mul_nonneg (RampEnergy.sqn _) (by decide)
  induction ap generalizing x with
  | nil => simp [empty]
  | @atom y n a d aff =>
    cases n with
    | zero => simp [empty,total]
    | succ n =>
      rw [Int.natCast_one,Int.one_mul]
      exact atomCap x y bin n j s l within a d aff
  | @join y n m k r _ _ ih it =>
    rw [Int.natCast_add,splitSum,Int.mul_add c]
    exact joinCap k r (c*total n (sq y)) (c*total m (sq (shift y n))) _ _ _
      (by omega) (by omega) (Int.mul_nonneg cp (energyPos _ _))
      (Int.mul_nonneg cp (energyPos _ _)) (ih x bin) (it (shift x n) (fun i => bin _))
      (weNonneg _ _ (fun _ => nn _)) (weTriangle j _ _ _ (fun i => triangle x y n m i s l))

#print axioms splitProduct
#print axioms triangle
#print axioms necessity
end TripleSearch.Trace
