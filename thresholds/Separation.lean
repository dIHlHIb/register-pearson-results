import Narrow
namespace GridCost
variable {n k i j w : Nat} {H F : Nat → Nat}
variable [NeZero w] {s : List (Gate w)} {g : Gate w}

def rectH (i j k : Nat) := if k≤i then j+1 else 0

def Stair (H : Nat → Nat) (i j r : Nat) :=
  (∀ x, x≤i → H x=j+1-(x-r)) ∧ H (i+1)=0

theorem retreat {r : Nat} (ri : r+1≤i) (e : Stair H i j (r+1)) (z : ∀ x, i<x → H x=0) :
    Stair (back H) i j r ∧ ∀ x, i<x → back H x=0 := by
  have none (x : Nat) (p : i<x) : back H x=0 := by
    have := z x p;have := z (x+1) (by omega);unfold back;omega
  refine ⟨⟨?_,none _ (by omega)⟩,none⟩
  intro x l
  have := e.1 x l
  unfold back
  by_cases u : x=i
  · subst x
    have := e.2
    omega
  have := e.1 (x+1) (by omega);omega

omit [NeZero w] in
theorem peak {r : Nat} (ri : r≤i) (room : Fits w n H) (v : Stair H i j r)
    (z : ∀ x, i<x → H x=0) (ij : i≤j) (l : r+i<n) : i+2≤w := by
  induction r generalizing H n with
  | zero =>
    have all (k) (p : k≤i+1) : cnt k (fall H)=k := by
      induction k with
      | zero => rfl
      | succ k ih =>
        have h : fall H k := by
          have := v.1 k (by omega)
          unfold fall
          by_cases u : k=i
          · subst k;have := v.2;omega
          have := v.1 (k+1) (by omega);omega
        rw [cnt,if_pos h,ih (by omega)]
    have := all (i+1) (by omega)
    have := mono (by omega : i+1≤n) (fall H)
    cases n with
    | zero => omega
    | succ n => rw [Fits] at room;omega
  | succ r ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [Fits] at room
      obtain ⟨u,a⟩ := retreat ri v z
      exact ih (by omega) room.2 u a (by omega)

theorem rectSum (n i j : Nat) : total (rectH i j) n=min n (i+1)*(j+1) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total,ih]
    by_cases z : n≤i
    · rw [Nat.min_eq_left (by omega : n≤i+1),Nat.min_eq_left (by omega : n+1≤i+1),Nat.succ_mul]
      simp [rectH,z]
    rw [Nat.min_eq_right (by omega : i+1≤n),Nat.min_eq_right (by omega : i+1≤n+1)]
    simp [rectH,z]

theorem sharpPeak (ij : i≤j) (l : i+j+1≤n) :
    (∃ s : List (Gate w), s.length=n ∧ Solves s (i+2) (j+2) ∧
      size s=n+1+(i+1)*(j+1)) ↔ i+2≤w := by
  constructor
  · rintro ⟨s,e,p,c⟩
    subst n
    have v : Valid s.length (rectH i j) := by
      constructor
      · intro k a;unfold rectH;split <;> omega
      intro k a;unfold rectH;split <;> split <;> omega
    have h : Covers s (rectH i j) := by
      intro k _
      unfold rectH
      split
      · exact atMost p (by assumption)
      omega
    have cost : size s≤s.length+1+total (rectH i j) (s.length+1) := by
      rw [rectSum,Nat.min_eq_right (by omega : i+1≤s.length+1)];omega
    have z : Stair (rectH i j) i j i := by
      constructor
      · intro x a;simp [rectH,a,Nat.sub_eq_zero_of_le a]
      simp [rectH]
    exact peak (Nat.le_refl _) (rigidity v h cost).1 z (by intro x a;simp [rectH,Nat.not_le_of_gt a])
      ij (by omega)
  intro h
  exact arbitraryGap l (by omega)

theorem separationFamily (m : Nat) (p : 0<m) :
    (∃ s : List (Gate 3), s.length=m*m+2 ∧ Solves s (m+2) (m+2) ∧
      size s=m*m+2+1+(m+1)*(m+1)+(m-1)*(m-1)) ∧
    ((∃ s : List (Gate w), s.length=m*m+2 ∧ Solves s (m+2) (m+2) ∧
      size s=m*m+2+1+(m+1)*(m+1)) ↔ m+2≤w) := by
  have z : m + m + 1 + (m-1)*(m-1) = m*m+2 := by
    cases m with
    | zero => omega
    | succ m =>
      simp only [Nat.add_sub_cancel,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one];omega
  refine ⟨?_,sharpPeak (Nat.le_refl _) (by omega)⟩
  obtain ⟨s,l,h,c⟩ := Narrow.threeOptimal p p (Nat.le_refl _)
  refine ⟨s,l,h,?_⟩
  simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one];omega

#print axioms sharpPeak
#print axioms separationFamily
end GridCost
