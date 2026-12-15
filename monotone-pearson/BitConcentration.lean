import VariationBudget
namespace ScaleWindow
open VariationBudget
variable {n i j D P A B : Nat} {f : Nat → Nat}

theorem split (f : Nat → Nat) (i j : Nat) :
    total f (i+j)=total f i+total (fun h => f (i+h)) j := by
  induction j with
  | zero => simp [total]
  | succ j ih => rw [Nat.add_succ,total,ih,total,Nat.add_assoc]

theorem leftSeries (n : Nat) (f : Nat → Nat) (A B : Nat)
    (h : ∀ i, i<n → 2^(n-i)*f i*A≤B) : total f n*A≤B := by
  induction n generalizing A with
  | zero => simp [total]
  | succ n ih =>
    have t := ih (2*A) (by
      intro i hi
      have g := h i (by omega)
      rw [show n+1-i=n-i+1 by omega,Nat.pow_succ] at g
      exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) g)
    have u := h n (by omega)
    rw [show n+1-n=1 by omega,Nat.pow_one,Nat.mul_assoc] at u
    rw [Nat.mul_left_comm] at t
    rw [total,Nat.add_mul]; omega

theorem rightSeries (n : Nat) (f : Nat → Nat) (A B : Nat)
    (h : ∀ j, j<n → 2^j*f j*A≤B) : total f n*A≤2*B := by
  induction n generalizing f A with
  | zero => simp [total]
  | succ n ih =>
    have t := ih (fun j => f (1+j)) (2*A) (by
      intro j hj
      have g := h (1+j) (by omega)
      rw [Nat.pow_add,Nat.pow_one] at g
      exact Nat.le_trans (Nat.le_of_eq (by dsimp; ac_rfl)) g)
    have u := h 0 (by omega)
    rw [Nat.pow_zero,Nat.one_mul] at u
    rw [Nat.mul_left_comm] at t
    rw [Nat.add_comm n 1,split,Nat.add_mul,show total f 1=f 0 by simp [total]]
    omega

/-- A cost profile with cross-scale decay after D levels. -/
def Decay (f : Nat → Nat) (n D P : Nat) :=
  ∀ i j, i≤j → j<n → 2^j*(f i*f j)≤2^(i+D)*P

theorem rectangle (h : Decay f n D P) (e : i+D+j=n) :
    total f i*total (fun k => f (i+D+k)) j≤2*P := by
  rw [Nat.mul_comm]
  apply rightSeries
  intro k hk
  rw [Nat.mul_comm _ (total _ i)]
  apply leftSeries
  intro l hl
  have u := h l (i+D+k) (by omega) (by omega)
  rw [show i+D+k=l+D+(i-l)+k by omega,Nat.pow_add _ (l+D+(i-l)),Nat.pow_add _ (l+D),show l+D+(i-l)+k=i+D+k by omega] at u
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (a:=2) (n:=l+D) (by decide))
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) u

theorem quartile (pos : 0<total f n) :
    ∃ i, i<n ∧ 4*total f i≤total f n ∧ total f n<4*total f (i+1) := by
  suffices ∀ k, k≤n → total f n<4*total f k →
      ∃ i, i<k ∧ 4*total f i≤total f n ∧ total f n<4*total f (i+1) from
    this n (by omega) (by omega)
  intro k
  induction k with
  | zero => simp [total]
  | succ k ih =>
    intro le u
    by_cases t : 4*total f k≤total f n
    · exact ⟨k,by omega,t,u⟩
    obtain ⟨i,p,v,b⟩ := ih (by omega) (by omega)
    exact ⟨i,by omega,v,b⟩

/-- Either the total is small or one interval of D+1 consecutive levels
contains at least half of the cost, independent of the number of levels. -/
theorem concentrate (h : Decay f n D P) :
    total f n*total f n≤32*P ∨
    ∃ i j, i+j≤n ∧ j≤D+1 ∧ total f n≤2*total (fun k => f (i+k)) j := by
  by_cases b : total f n=0
  · exact .inl (by rw [b]; simp)
  obtain ⟨i,hi,u,v⟩ := quartile (Nat.pos_of_ne_zero b)
  by_cases short : n≤i+(D+1)
  · have t := split f i (n-i)
    rw [Nat.add_sub_of_le (by omega)] at t
    exact .inr ⟨i,n-i,by omega,by omega,by omega⟩
  by_cases hit : total f n≤2*total (fun k => f (i+k)) (D+1)
  · exact .inr ⟨i,D+1,by omega,by omega,hit⟩
  left
  let j := n-(i+1+D)
  have e : i+1+D+j=n := by unfold j; omega
  have m := rectangle h e
  have t := split f (i+1+D) j
  rw [e,show total f (i+1+D)=total f i+total (fun k => f (i+k)) (D+1) by
    rw [show i+1+D=i+(D+1) by omega,split]] at t
  have w : total f n≤4*total (fun k => f (i+1+D+k)) j := by omega
  have p := Nat.mul_le_mul (Nat.le_of_lt v) w
  rw [show 4*total f (i+1)*(4*total (fun k => f (i+1+D+k)) j)=
    16*(total f (i+1)*total (fun k => f (i+1+D+k)) j) by
      rw [show 16=4*4 by decide]; ac_rfl] at p
  omega

#print axioms concentrate
end ScaleWindow
