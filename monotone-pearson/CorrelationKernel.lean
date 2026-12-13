import Std

/-! Causal convolution on integer sequences. Samples at negative indices
are zero, including at each intermediate backward difference. -/
namespace CorrelationKernel

abbrev Seq := Nat → Int

def prev (f : Seq) : Seq
  | 0 => 0
  | n + 1 => f n

def d (f : Seq) : Seq := fun n => f n - prev f n
def d2 (f : Seq) : Seq := d (d f)
def d4 (f : Seq) : Seq := d2 (d2 f)

def conv : Seq → Seq → Nat → Int
  | f, g, 0 => f 0 * g 0
  | f, g, n + 1 => f 0 * g (n + 1) + conv (fun i => f (i + 1)) g n

theorem conv_eq_sum (f g : Seq) (n : Nat) :
    conv f g n = ((List.range (n + 1)).map (fun i => f i * g (n - i))).sum := by
  induction n generalizing f with
  | zero => simp [conv, List.range_succ]
  | succ n ih =>
    rw [conv, ih, List.range_succ_eq_map (n := n + 1)]
    simp [List.map_map, Function.comp_def]

private theorem conv_sub_left (f h g : Seq) (n : Nat) :
    conv (fun i => f i - h i) g n = conv f g n - conv h g n := by
  induction n generalizing f h with
  | zero => simp [conv, Int.sub_mul]
  | succ n ih =>
    simp only [conv, Int.sub_mul]
    rw [ih (fun i => f (i + 1)) (fun i => h (i + 1))]
    omega

private theorem conv_sub_right (f g h : Seq) (n : Nat) :
    conv f (fun i => g i - h i) n = conv f g n - conv f h n := by
  induction n generalizing f with
  | zero => simp [conv, Int.mul_sub]
  | succ n ih =>
    simp only [conv, Int.mul_sub]
    rw [ih]
    omega

private theorem conv_prev_left (f g : Seq) (n : Nat) :
    conv (prev f) g n = prev (conv f g) n := by
  cases n <;> simp [conv, prev]

private theorem conv_prev_right (f g : Seq) (n : Nat) :
    conv f (prev g) n = prev (conv f g) n := by
  induction n generalizing f with
  | zero => simp [conv, prev]
  | succ n ih =>
    rw [conv, ih]
    cases n <;> simp [prev, conv]

theorem d_conv_left (f g : Seq) : d (conv f g) = conv (d f) g := by
  funext n
  change conv f g n - prev (conv f g) n = conv (fun i => f i - prev f i) g n
  rw [conv_sub_left, conv_prev_left]

theorem d_conv_right (f g : Seq) : d (conv f g) = conv f (d g) := by
  funext n
  change conv f g n - prev (conv f g) n = conv f (fun i => g i - prev g i) n
  rw [conv_sub_right, conv_prev_right]

theorem d4_conv (f g : Seq) : d4 (conv f g) = conv (d2 f) (d2 g) := by
  unfold d4 d2
  rw [d_conv_left f g, d_conv_left (d f) g, d_conv_right (d (d f)) g,
    d_conv_right (d (d f)) (d g)]

private theorem conv_zero (f g : Seq) (n : Nat)
    (h : ∀ i j, i + j = n → f i = 0 ∨ g j = 0) : conv f g n = 0 := by
  induction n generalizing f with
  | zero => exact Int.mul_eq_zero.mpr (h 0 0 rfl)
  | succ n ih =>
    have head : f 0 * g (n+1) = 0 :=
      Int.mul_eq_zero.mpr (h 0 (n+1) (Nat.zero_add _))
    have tail := ih (fun i => f (i+1)) (fun i j e => h (i+1) j (by omega))
    rw [conv, head, tail, Int.zero_add]

/-- Outside the sumset of the two second-difference supports, the fourth
difference vanishes. Cancellation between pairs is allowed inside the sumset. -/
theorem d4_conv_zero_off (f g : Seq) (n : Nat)
    (off : ¬ ∃ i j, i+j = n ∧ d2 f i ≠ 0 ∧ d2 g j ≠ 0) :
    d4 (conv f g) n = 0 := by
  rw [d4_conv]
  apply conv_zero
  intro i j hij
  by_cases hi : d2 f i = 0
  · exact Or.inl hi
  · by_cases hj : d2 g j = 0
    · exact Or.inr hj
    · exact False.elim (off ⟨i, j, hij, hi, hj⟩)

theorem d2_zero_of_equal_step (f : Seq) (n : Nat)
    (h : f (n+2) - f (n+1) = f (n+1) - f n) : d2 f (n+2) = 0 := by
  change (f (n+2) - f (n+1)) - (f (n+1) - f n) = 0
  omega

#print axioms conv_eq_sum
#print axioms d_conv_left
#print axioms d_conv_right
#print axioms d4_conv
#print axioms d4_conv_zero_off
#print axioms d2_zero_of_equal_step

end CorrelationKernel
