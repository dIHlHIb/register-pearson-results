import WordShort
namespace TripleSearch

open Coherent CorrelationKernel PatternBound Carrier MarginRaw PieceSigns BlockError
variable {n : Nat} {f g v : Seq} {T P D : Int}

/-- Upper certificate on a path. f is projected energy, g is text
starts, and v lists the potentials along successive vertices. -/
theorem pathBudget (edge : ∀ i, i<n → f i≤T+P*g i+v (i+1)-v i) :
    total n f ≤ (n:Int)*T+P*total n g+v n-v 0 := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have a := ih (fun i l => edge i (by omega))
    have b := edge n (by omega)
    rw [total,total.eq_2 _ n,Int.natCast_add,Int.natCast_one,Int.add_mul,Int.mul_add,Int.one_mul]
    omega

theorem closedBudget (edge : ∀ i, i<n → f i≤T+P*g i+v (i+1)-v i)
    (cycle : v n=v 0) :
    total n f≤(n:Int)*T+P*total n g := by
  have := pathBudget edge; omega

theorem supporting (n : Nat) (x y : Seq) :
    total n (fun i => 2*x i*y i-x i*x i)≤total n (sq y) := by
  apply mono; intro i _
  have a := RampEnergy.sqn (y i-x i)
  rw [Int.sub_mul,Int.mul_sub,Int.mul_sub,Int.mul_comm (y i) (x i)] at a
  unfold sq; rw [Int.mul_assoc]; omega

theorem positiveMix (n : Nat) (w z : Seq) (h : ∀ i, i<n → 0≤w i)
    (p : ∀ i, i<n → D≤z i) :
    D * total n w ≤ total n (fun i => w i*z i) := by
  rw [←left]
  apply mono; intro i hi
  rw [Int.mul_comm D]; exact Int.mul_le_mul_of_nonneg_left (p i hi) (h i hi)

/-- Exact lower certificate. Each column is a vector of features, one
per projected coordinate in a direct sum of weighted edges. A linear
lower support valid on each column survives every convex combination.
Columns are scaled so that the integer mixture has no denominator. -/
def average (k : Nat) (w : Seq) (x : Nat → Seq) : Seq :=
  fun j => total k (fun i => w i*x i j)

theorem columnBound (k n : Nat) (w z : Seq) (x : Nat → Seq)
    (h : ∀ i, i<k → 0≤w i) (p : ∀ i, i<k →
    D+total n (sq z) ≤ total k w*total n (fun j => 2*z j*x i j)) :
    D≤total n (sq (average k w x)) ∨ total k w=0 := by
  have a := positiveMix k w (fun i => total k w*total n (fun j => 2*z j*x i j)) h p
  let b := total k w
  have t : total k (fun i => w i*(b*total n (fun j => 2*z j*x i j))) =
      b*total n (fun j => 2*z j*average k w x j) := by
    rw [←left]
    have r : total k (fun i => w i*(b*total n (fun j => 2*z j*x i j))) =
        total k (fun i => total n (fun j => b*(2*z j*(w i*x i j)))) := by
      apply congrSum; intro i _
      rw [←left,←left]
      apply congrSum; intro j _; ac_rfl
    rw [r]
    clear p a r
    induction n with
    | zero => simp [total,Carrier.flat]
    | succ n ih =>
      simp only [total.eq_2,Carrier.add]
      rw [ih,left,left,left]; rfl
  change _ ≤ total k (fun i => w i*(b*total n (fun j => 2*z j*x i j))) at a
  rw [t,Int.mul_comm] at a
  have nn := nonneg k w h
  by_cases zero : total k w=0
  · exact .inr zero
  left
  have u := Int.le_of_mul_le_mul_left a (show 0<b by unfold b; omega)
  have s := supporting n z (average k w x)
  rw [Carrier.sub] at s
  change total n _-total n (sq z) ≤ _ at s
  omega

#print axioms pathBudget
#print axioms closedBudget
#print axioms supporting
#print axioms columnBound
end TripleSearch
