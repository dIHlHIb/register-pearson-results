import Std
namespace GridCost
open Classical
noncomputable section
variable {n m k a b i j : Nat} {P Q : Nat → Prop}

def cnt : Nat → (Nat → Prop) → Nat
  | 0, _ => 0
  | t+1, f => cnt t f + if f t then 1 else 0

theorem mono (h : n≤m) (f : Nat → Prop) : cnt n f ≤ cnt m f := by
  induction m with
  | zero => have : n=0 := by omega
            simp [this]
  | succ m ih =>
    by_cases a : n=m+1
    · simp [a]
    specialize ih (by omega)
    rw [cnt];omega

theorem sumLE (h : ∀ i, i<n → P i → Q i) : cnt n P ≤ cnt n Q := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    specialize ih (fun i u => h i (by omega))
    specialize h n (by omega)
    simp only [cnt];split <;> split <;> first | omega | exact False.elim (by solve_by_elim)

theorem disjLE {R : Nat → Prop} (h : ∀ i, i<n → P i → R i)
    (g : ∀ i, i<n → Q i → R i) (e : ∀ i, i<n → P i → ¬ Q i) :
    cnt n P + cnt n Q ≤ cnt n R := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    specialize ih (fun i u => h i (by omega)) (fun i u => g i (by omega))
      (fun i u => e i (by omega))
    specialize h n (by omega);specialize g n (by omega);specialize e n (by omega)
    simp only [cnt];split <;> split <;> split <;> first | omega | exact False.elim (by solve_by_elim)

theorem shifted (f : Nat → Prop) (n : Nat) :
    cnt (n+1) (fun k => 0<k ∧ f (k-1)) = cnt n f := by
  induction n with
  | zero => simp [cnt]
  | succ n ih => rw [cnt,ih];simp [cnt]

theorem rankLt (h : P i) (l : i<j) : cnt i P < cnt j P := by
  have := mono l P
  rw [cnt,if_pos h] at this;omega

theorem embed (f : Nat → Nat) (r : ∀ i, i<n → P i → f i<m)
    (h : ∀ i j, i<n → j<n → P i → P j → f i=f j → i=j) : cnt n P ≤ m := by
  induction n generalizing m f with
  | zero => simp [cnt]
  | succ n ih =>
    rw [cnt]
    by_cases u : P n
    · rw [if_pos u]
      have ne (i) (a : i<n) (b : P i) : f i ≠ f n := by
        intro t; have := h i n (by omega) (by omega) b u t;omega
      let g (i : Nat) := if f i<f n then f i else f i-1
      have top := r n (by omega) u
      have b : cnt n P ≤ m-1 := by
        apply ih g
        · intro i a v
          have := ne i a v; have := r i (by omega) v;unfold g;split <;> omega
        intro i j a b v w e
        apply h i j (by omega) (by omega) v w
        have := ne i a v;have := ne j b w;unfold g at e
        split at e <;> split at e <;> omega
      omega
    · rw [if_neg u,Nat.add_zero]
      exact ih f (fun i a => r i (by omega)) (fun i j a b => h i j (by omega) (by omega))

def ends (E : Nat → Prop) (k : Nat) := E k ∧ ¬E (k+1)
def kept (L H : Nat) (E : Nat → Prop) (k : Nat) :=
  L ≤ k ∧ k ≤ H ∧ ¬(0<k ∧ ends E (k-1))

theorem census {L H t : Nat} {E : Nat → Prop} (l : L ≤ H) (h : H ≤ t)
    (b : ∀ k, E k → L≤k ∧ k<H) :
    cnt (t+1) (kept L H E) + cnt t (ends E) = H+1-L := by
  have part (n : Nat) : cnt n (kept L H E) + cnt n (fun k => 0<k ∧ ends E (k-1))
      = min n (H+1) - L := by
    induction n with
    | zero => simp [cnt]
    | succ n ih =>
      simp only [cnt,kept] at ih ⊢
      by_cases e : 0<n ∧ ends E (n-1)
      · have := b (n-1) e.2.1
        rw [if_pos e, if_neg (fun h => h.2.2 e)]; omega
      rw [if_neg e]
      split
      · omega
      · rename_i no
        have : ¬(L≤n ∧ n≤H) := fun a => no ⟨a.1,a.2,e⟩
        omega
  have := part (t+1)
  rw [shifted] at this;omega

end

end GridCost
