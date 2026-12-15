import Envelope
namespace GridCost
variable {n k i j w : Nat} {H F : Nat → Nat}

structure Valid (n : Nat) (H : Nat → Nat) : Prop where
  fits : ∀ i, i≤n → i + H i ≤ n
  down : ∀ i, i<n → H (i+1) ≤ H i

theorem Valid.zero (v : Valid n H) : H n=0 := by
  have := v.fits n (Nat.le_refl _);omega

theorem Valid.ordered (v : Valid n H) (p : i≤j) (e : j≤n) : H j≤H i := by
  induction j with
  | zero =>
    have : i=0 := by omega
    subst i;omega
  | succ j ih =>
    by_cases z : i=j+1
    · subst i;omega
    have := v.down j (by omega)
    specialize ih (by omega) (by omega);omega

def back (H : Nat → Nat) (k : Nat) := max (H k-1) (H (k+1))
def fall (H : Nat → Nat) (k : Nat) := H (k+1)<H k
def headAt (H : Nat → Nat) (k : Nat) := k=0 ∨ (0<k ∧ fall H (k-1))

def Fits (w : Nat) : Nat → (Nat → Nat) → Prop
  | 0, _ => True
  | n+1, H => cnt (n+1) (fall H)+1≤w ∧ Fits w n (back H)

theorem Valid.prev (v : Valid (n+1) H) : Valid n (back H) := by
  constructor
  · intro i l
    have := v.fits i (by omega)
    have := v.fits (i+1) (by omega)
    unfold back;omega
  intro i l
  have := v.down i (by omega)
  have := v.down (i+1) (by omega)
  unfold back;omega

theorem slope (v : Valid n H) :
    total H (n+1) = total (back H) n + cnt n (fall H) := by
  have sum (m) (l : m≤n) : total H m=total (back H) m + cnt m (fall H) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [total,total,cnt]
      specialize ih (by omega)
      have := v.down m (by omega)
      have e : back H m=max (H m-1) (H (m+1)) := rfl
      split
      · rename_i f;unfold fall at f;omega
      · rename_i f;unfold fall at f;omega
  rw [total,v.zero,Nat.add_zero]
  exact sum _ (by omega)

theorem headCount (H : Nat → Nat) (n : Nat) :
    cnt (n+1) (headAt H) = cnt n (fall H)+1 := by
  induction n with
  | zero => simp [cnt,headAt]
  | succ n ih =>
    rw [cnt,ih,cnt.eq_2 (fall H) n]
    have z : headAt H (n+1) ↔ fall H n := by simp [headAt]
    by_cases u : fall H n <;> simp [z,u] <;> omega

theorem representative (H : Nat → Nat) (i : Nat) :
    ∃ j, headAt H j ∧ j≤i ∧ H j≤H i := by
  induction i with
  | zero => exact ⟨0,.inl rfl,by omega,by omega⟩
  | succ i ih =>
    by_cases f : fall H i
    · exact ⟨i+1,.inr ⟨by omega,f⟩,by omega,by omega⟩
    obtain ⟨j,e,m,u⟩ := ih
    unfold fall at f
    exact ⟨j,e,by omega,by omega⟩

theorem wideEnough (H : Nat → Nat) (u : n+1≤w) : Fits w n H := by
  induction n generalizing H with
  | zero => exact True.intro
  | succ n ih =>
    rw [Fits]
    refine ⟨?_,ih _ (by omega)⟩
    have b : cnt (n+1) (fall H)≤n+1 := by
      apply embed id
      · exact fun _ a _ => a
      exact fun _ _ _ _ _ _ e => e
    omega

#print axioms slope
end GridCost
