import Std

/-! A positive shift of a pulse with an initial increasing ramp loses
correlation. Indices outside the left boundary are filled with zero. -/
namespace TentLoss

def total : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n+1, f => total n f + f n

def shift (f : Nat → Int) (d i : Nat) : Int := if i < d then 0 else f (i-d)

def R (f : Nat → Int) (L d : Nat) : Int :=
  total L (fun i => f i * shift f d i)

def energy (f : Nat → Int) (L : Nat) : Int := total L (fun i => f i * f i)

private theorem square (x : Int) : 0 ≤ x*x := by
  by_cases p : 0 ≤ x
  · exact Int.mul_nonneg p p
  · have h := Int.mul_nonneg (show 0 ≤ -x by omega) (show 0 ≤ -x by omega)
    simpa only [Int.neg_mul,Int.mul_neg,Int.neg_neg] using h

private theorem growing (f : Nat → Int) (nonneg : ∀ i, 0 ≤ f i) {a b : Nat}
    (ab : a ≤ b) : total a f ≤ total b f := by
  induction b with
  | zero =>
    have e : a=0 := by omega
    simp [e]
  | succ b ih =>
    by_cases eq : a=b+1
    · simp [eq]
    · have := ih (by omega)
      have := nonneg b
      rw [total]
      omega

theorem shifted_energy (f : Nat → Int) (L d : Nat) :
    energy (shift f d) L = energy f (L-d) := by
  induction L with
  | zero => simp [energy,total]
  | succ L ih =>
    change energy (shift f d) L + shift f d L * shift f d L = _
    rw [ih]
    by_cases lt : L<d
    · have a : L-d=0 := by omega
      have b : L+1-d=0 := by omega
      simp [shift,lt,a,b]
    · have e : L+1-d = (L-d)+1 := by omega
      rw [e]
      simp [energy,total,shift,lt]

private theorem point (x y : Int) : 2*(x*y)+(x-y)*(x-y)=x*x+y*y := by
  simp only [Int.sub_mul,Int.mul_sub,Int.mul_comm y x]
  omega

private theorem energy_identity (f g : Nat → Int) (L : Nat) :
    2 * total L (fun i => f i*g i) + energy (fun i => f i-g i) L =
    energy f L + energy g L := by
  induction L with
  | zero => simp [energy,total]
  | succ L ih =>
    simp only [energy,total] at ih ⊢
    have := point (f L) (g L)
    omega

theorem ramp_loss (f : Nat → Int) (L h d : Nat)
    (inside : h<L) (pos : 1≤d) (ramp : ∀ i, i≤h → f i=(i:Int)) :
    (h:Int) ≤ energy (fun i => f i-shift f d i) L := by
  have prefixLoss (j : Nat) (hj : j≤h) :
      (j:Int) ≤ energy (fun i => f i-shift f d i) (j+1) := by
    induction j with
    | zero => simpa [energy,total] using square (f 0-shift f d 0)
    | succ j ih =>
      have prior := ih (by omega)
      have delta : 1 ≤ f (j+1) - shift f d (j+1) := by
        rw [ramp (j+1) hj]
        unfold shift
        split
        · omega
        · rw [ramp _ (by omega)]
          omega
      have sign : 0 ≤ f (j+1) - shift f d (j+1) := by omega
      have sq := Int.mul_le_mul_of_nonneg_left delta sign
      simp only [Int.mul_one] at sq
      change _ ≤ energy (fun i => f i-shift f d i) (j+1) +
        (f (j+1)-shift f d (j+1))*(f (j+1)-shift f d (j+1))
      omega
  exact Int.le_trans (prefixLoss h (Nat.le_refl _))
    (growing _ (fun i => square (f i-shift f d i)) (by omega))

theorem autocorrelation (f : Nat → Int) (L h d : Nat)
    (inside : h<L) (pos : 1≤d) (ramp : ∀ i, i≤h → f i=(i:Int)) :
    2*R f L d + (h:Int) ≤ 2*R f L 0 := by
  have delta := ramp_loss f L h d inside pos ramp
  have identity := energy_identity f (shift f d) L
  rw [shifted_energy] at identity
  have le : energy f (L-d) ≤ energy f L :=
    growing _ (fun i => square (f i)) (Nat.sub_le _ _)
  have self : R f L 0 = energy f L := by simp [R,energy,shift]
  rw [self]
  change 2*total L (fun i => f i*shift f d i) + (h:Int) ≤ 2*energy f L
  omega

/-- A ramp of height 16t leaves at least 4t slack even after the full
positive contribution of an auxiliary family bounded by 4t in total. -/
theorem gated (f : Nat → Int) (L t d : Nat) (extra : Int)
    (inside : 16*t<L) (pos : 1≤d) (ramp : ∀ i, i≤16*t → f i=(i:Int))
    (cap : extra ≤ 4*(t:Int)) :
    R f L d + extra + 4*(t:Int) ≤ R f L 0 := by
  have h := autocorrelation f L (16*t) d inside pos ramp
  simp only [Int.natCast_mul,Int.cast_ofNat_Int] at h
  omega

#print axioms shifted_energy
#print axioms ramp_loss
#print axioms autocorrelation
#print axioms gated
end TentLoss
