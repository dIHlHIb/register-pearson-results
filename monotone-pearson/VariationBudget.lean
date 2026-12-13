import PieceSigns
namespace VariationBudget
open PieceSigns

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total f n+f n

/-- The fee for an intersection of length i+1 is at most D/(i+1)^2.
    A single common denominator suffices for the entire finite instance. -/
theorem telescope {D : Nat} (f : Nat → Nat) (n : Nat)
    (fee : ∀ i, i≤n → (i+1)*(i+1)*f i≤D) :
    (n+1)*total f (n+1)+D≤2*((n+1)*D) := by
  induction n with
  | zero =>
    have := fee 0 (by omega)
    simp [total] at *
    omega
  | succ n ih =>
    have old := ih (fun i h => fee i (by omega))
    have curr := fee (n+1) (by omega)
    let k := n+1
    let s := total f k
    let a := f k
    change k*s+D≤2*(k*D) at old
    change (k+1)*(k+1)*a≤D at curr
    change (k+1)*(s+a)+D≤2*((k+1)*D)
    have u := Nat.mul_le_mul_left (k+1) old
    have v := Nat.le_trans (Nat.mul_le_mul_right a
      (Nat.mul_le_mul_right (k+1) (Nat.le_succ k))) curr
    apply Nat.le_of_mul_le_mul_left _ (show 0<k by unfold k; omega)
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul,
      Nat.mul_assoc,Nat.mul_left_comm k 2] at u v ⊢
    omega

theorem clipped {D : Nat} (f : Nat → Nat) (n : Nat)
    (fee : ∀ i, i<n → (i+1)*(i+1)*f i≤D) :
    total f n≤2*D := by
  cases n with
  | zero => simp [total]
  | succ n =>
    have h := telescope f n (fun i hi => fee i (by omega))
    apply Nat.le_of_mul_le_mul_left _ (show 0<n+1 by omega)
    rw [Nat.mul_left_comm]
    omega

theorem perSegment {D l r full : Nat} (p q a b : Nat → Nat) (n : Nat)
    (endpoints : l+r≤2*D) (all : full≤D)
    (fees : ∀ i, i<n → ∀ f∈[p,q,a,b], (i+1)*(i+1)*f i≤D) :
    l+r+full+total p n+total q n≤7*D ∧ total a n+total b n≤4*D := by
  have h₁ := clipped p n (fun i hi => fees i hi p (by simp))
  have h₂ := clipped q n (fun i hi => fees i hi q (by simp))
  have h₃ := clipped a n (fun i hi => fees i hi a (by simp))
  have h₄ := clipped b n (fun i hi => fees i hi b (by simp))
  omega

theorem edgeSum (s : Nat → Bool) (p q : Nat → Nat) (n D G : Nat)
    (fee : ∀ i, i<n → 4*D*jump (s i) (s (i+1))≤
      G*(384*p i+256*q i)) :
    4*D*switches n s≤G*(384*total p n+256*total q n) := by
  induction n with
  | zero => simp [switches,total]
  | succ n ih =>
    have old := ih (fun i hi => fee i (by omega))
    have e := fee n (by omega)
    rw [switches,total,total,Nat.mul_add]
    apply Nat.le_trans (Nat.add_le_add old e)
    rw [←Nat.mul_add]
    apply Nat.mul_le_mul_left
    simp only [Nat.mul_add]
    omega

/-- G is an upper bound for the reciprocal squared margin. -/
theorem runsBound (s : Nat → Bool) (p q : Nat → Nat) (n D G r : Nat)
    (dp : 0<D)
    (fee : ∀ i, i<n → 4*D*jump (s i) (s (i+1))≤G*(384*p i+256*q i))
    (payP : total p n≤7*(r*D)) (payQ : total q n≤4*(r*D)) :
    runs n s≤1+464*(r*G) := by
  have u := edgeSum s p q n D G fee
  have v := Nat.mul_le_mul_left G
    (show 384*total p n+256*total q n≤3712*(r*D) by omega)
  rw [show G*(3712*(r*D))=4*D*(928*(r*G)) by
    change G*((4*928)*(r*D))=_
    ac_rfl] at v
  have lim := Nat.le_of_mul_le_mul_left (Nat.le_trans u v) (show 0<4*D by omega)
  have cnt := runCount n s
  split at cnt <;> split at cnt <;> omega

#print axioms telescope
#print axioms clipped
#print axioms perSegment
#print axioms edgeSum
#print axioms runsBound
end VariationBudget
