import CorrelationKernel

/-! Reconstruction of a causally zero-extended sequence from its fourth
backward difference. All identities are integer identities, scaled by six. -/
namespace SparseReadout
open CorrelationKernel

def cubic (n : Nat) : Int := ((n : Int)+1) * ((n : Int)+2) * ((n : Int)+3)

private def impulse (n : Nat) : Int := if n = 0 then 6 else 0

private theorem cubic_d4 : d4 cubic = impulse := by
  funext n
  rcases n with _ | n
  · decide
  rcases n with _ | n
  · decide
  rcases n with _ | n
  · decide
  rcases n with _ | n
  · decide
  simp only [d4, d2, d, prev, cubic, impulse, Nat.succ_ne_zero, if_false, Int.natCast_succ,
    Int.add_mul, Int.mul_add, Int.mul_one, Int.one_mul]
  omega

private theorem scaled_identity (f : Seq) (n : Nat) : conv f impulse n = 6 * f n := by
  induction n generalizing f with
  | zero => simp [conv, impulse, Int.mul_comm]
  | succ n ih => rw [conv, ih]; simp [impulse]

private theorem transfer (f g : Seq) : conv (d f) g = conv f (d g) :=
  (d_conv_left f g).symm.trans (d_conv_right f g)

theorem reconstruct (f : Seq) (n : Nat) :
    6 * f n = ((List.range (n+1)).map (fun u => d4 f u * cubic (n-u))).sum := by
  rw [← conv_eq_sum]
  unfold d4 d2
  rw [transfer (d (d (d f))) cubic, transfer (d (d f)) (d cubic),
    transfer (d f) (d (d cubic)), transfer f (d (d (d cubic)))]
  change 6 * f n = conv f (d4 cubic) n
  rw [cubic_d4, scaled_identity]

/-- Genuine convolution events are the convolution of the two input second
differences. Small indices use the same formula as all other indices. -/
theorem convolution_readout (f g : Seq) (n : Nat) :
    6 * conv f g n = ((List.range (n+1)).map (fun u =>
      conv (d2 f) (d2 g) u * cubic (n-u))).sum := by
  rw [← d4_conv, ← reconstruct]

def positions (e : Seq) (n : Nat) : List Nat :=
  (List.range (n+1)).filter (fun u => e u != 0)

def moment (e : Seq) (us : List Nat) (j : Nat) : Int :=
  (us.map (fun u => e u * (u : Int)^j)).sum

private theorem skip_zeros (e weight : Seq) (us : List Nat) :
    (us.map (fun u => e u * weight u)).sum =
      ((us.filter (fun u => e u != 0)).map (fun u => e u * weight u)).sum := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    by_cases hu : e u = 0 <;> simp [hu, ih]

private theorem kernel_expand (z u e : Int) :
    e*((z-u+1)*(z-u+2)*(z-u+3)) =
      ((z+1)*(z+2)*(z+3))*e - (3*z*z+12*z+11)*(e*u) +
      (3*z+6)*(e*u^2) - e*u^3 := by
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.sub_mul, Int.mul_sub,
    Int.add_mul, Int.mul_add, Int.mul_one, Int.one_mul]
  simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  simp only [← Int.mul_assoc]
  omega

def readout6 (z a b c e : Int) : Int :=
  ((z+1)*(z+2)*(z+3))*a - (3*z*z+12*z+11)*b + (3*z+6)*c - e

private theorem collect_moments (n : Nat) (e : Seq) (us : List Nat)
    (h : ∀ u ∈ us, u ≤ n) :
    (us.map (fun u => e u * cubic (n-u))).sum =
      readout6 n (moment e us 0) (moment e us 1) (moment e us 2) (moment e us 3) := by
  induction us with
  | nil => simp [moment, readout6]
  | cons u us ih =>
    have hu := h u (by simp)
    have rest := ih (fun v hv => h v (by simp [hv]))
    rw [List.map_cons, List.sum_cons, rest]
    rw [cubic, Int.ofNat_sub hu, kernel_expand]
    simp only [moment, List.map_cons, List.sum_cons, readout6, Int.mul_add,
      Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_one]
    omega

theorem four_moments (f : Seq) (n : Nat) :
    let e := d4 f
    let us := positions e n
    6 * f n = readout6 n (moment e us 0) (moment e us 1) (moment e us 2) (moment e us 3) := by
  dsimp only
  rw [reconstruct f n, skip_zeros (d4 f) (fun u => cubic (n-u))]
  apply collect_moments
  intro u hu
  have lt := List.mem_range.mp (List.mem_filter.mp hu).1
  omega

theorem convolution_four_moments (f g : Seq) (n : Nat) :
    let e := conv (d2 f) (d2 g)
    let us := positions e n
    6 * conv f g n =
      readout6 n (moment e us 0) (moment e us 1) (moment e us 2) (moment e us 3) := by
  rw [← d4_conv f g]
  exact four_moments (conv f g) n

#print axioms reconstruct
#print axioms convolution_readout
#print axioms four_moments
#print axioms convolution_four_moments

end SparseReadout
