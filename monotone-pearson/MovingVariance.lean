import Std

namespace MovingVariance

/-! ## Part 1: one-step change of the margin -/

/-- Variance margin `w*Q - S*S` for window width `w`, sum `S`, sum of squares `Q`. -/
def margin (w S Q : Int) : Int := w * Q - S * S

/-- `x` leaves, `y` enters: `S' = S - x + y`, `Q' = Q - x*x + y*y`.
The margin changes by `(y-x) * (w*(y+x) - 2*S - (y-x))`. -/
theorem margin_step (w S Q x y S' Q' : Int)
    (hS : S' = S - x + y) (hQ : Q' = Q - x * x + y * y) :
    margin w S' Q' - margin w S Q
      = (y - x) * (w * (y + x) - 2 * S - (y - x)) := by
  subst hS hQ
  unfold margin
  simp only [Int.mul_add, Int.add_mul, Int.sub_mul, Int.mul_sub]
  simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
  simp only [← Int.mul_assoc]
  omega

/-! ## Part 2: fifth forward difference -/

/-- Fifth forward difference `Δ⁵ f (t) = Σ_k (-1)^(5-k) C(5,k) f (t+k)`. -/
def fd5 (f : Nat → Int) (t : Nat) : Int :=
  f (t + 5) - 5 * f (t + 4) + 10 * f (t + 3) - 10 * f (t + 2) + 5 * f (t + 1) - f t

/-- Abstract version: window sums `S j`, `Q j` obey the sliding recurrence for the
five steps `j < 5`, with outgoing `X j` and incoming `Y j` affine in `j`.
Then `Δ⁵` of the margin, evaluated at `j = 0`, is zero. -/
theorem fifth_diff_of_affine (w : Int) (S Q X Y : Nat → Int) (x0 p y0 q : Int)
    (hS : ∀ j, j < 5 → S (j + 1) = S j - X j + Y j)
    (hQ : ∀ j, j < 5 → Q (j + 1) = Q j - X j * X j + Y j * Y j)
    (hX : ∀ j : Nat, j < 5 → X j = x0 + j * p)
    (hY : ∀ j : Nat, j < 5 → Y j = y0 + j * q) :
    margin w (S 5) (Q 5) - 5 * margin w (S 4) (Q 4) + 10 * margin w (S 3) (Q 3)
      - 10 * margin w (S 2) (Q 2) + 5 * margin w (S 1) (Q 1)
      - margin w (S 0) (Q 0) = 0 := by
  -- the five sliding steps
  have s0 : S 1 = S 0 - X 0 + Y 0 := hS 0 (by omega)
  have s1 : S 2 = S 1 - X 1 + Y 1 := hS 1 (by omega)
  have s2 : S 3 = S 2 - X 2 + Y 2 := hS 2 (by omega)
  have s3 : S 4 = S 3 - X 3 + Y 3 := hS 3 (by omega)
  have s4 : S 5 = S 4 - X 4 + Y 4 := hS 4 (by omega)
  have r0 : Q 1 = Q 0 - X 0 * X 0 + Y 0 * Y 0 := hQ 0 (by omega)
  have r1 : Q 2 = Q 1 - X 1 * X 1 + Y 1 * Y 1 := hQ 1 (by omega)
  have r2 : Q 3 = Q 2 - X 2 * X 2 + Y 2 * Y 2 := hQ 2 (by omega)
  have r3 : Q 4 = Q 3 - X 3 * X 3 + Y 3 * Y 3 := hQ 3 (by omega)
  have r4 : Q 5 = Q 4 - X 4 * X 4 + Y 4 * Y 4 := hQ 4 (by omega)
  -- affine data with numerals made explicit (omega normalises the Nat casts)
  have hx0 : X 0 = x0 := by have h := hX 0 (by omega); omega
  have hx1 : X 1 = x0 + p := by have h := hX 1 (by omega); omega
  have hx2 : X 2 = x0 + 2 * p := by have h := hX 2 (by omega); omega
  have hx3 : X 3 = x0 + 3 * p := by have h := hX 3 (by omega); omega
  have hx4 : X 4 = x0 + 4 * p := by have h := hX 4 (by omega); omega
  have hy0 : Y 0 = y0 := by have h := hY 0 (by omega); omega
  have hy1 : Y 1 = y0 + q := by have h := hY 1 (by omega); omega
  have hy2 : Y 2 = y0 + 2 * q := by have h := hY 2 (by omega); omega
  have hy3 : Y 3 = y0 + 3 * q := by have h := hY 3 (by omega); omega
  have hy4 : Y 4 = y0 + 4 * q := by have h := hY 4 (by omega); omega
  -- everything is now a polynomial in `w, S 0, Q 0, x0, p, y0, q`
  unfold margin
  rw [s4, s3, s2, s1, s0, r4, r3, r2, r1, r0,
      hx4, hx3, hx2, hx1, hx0, hy4, hy3, hy2, hy1, hy0]
  generalize S 0 = s, Q 0 = e
  simp only [Int.mul_add, Int.add_mul, Int.sub_mul, Int.mul_sub]
  simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
  simp only [← Int.mul_assoc]
  omega

/-! ## Actual moving windows over an arbitrary `Int` sequence -/

/-- `winSum f n t = f t + f (t+1) + ... + f (t+n-1)`. -/
def winSum (f : Nat → Int) : Nat → Nat → Int
  | 0, _ => 0
  | n + 1, t => winSum f n t + f (t + n)

/-- Sliding the window by one: drop `f t`, add `f (t+w)`. -/
theorem winSum_succ (f : Nat → Int) (w t : Nat) :
    winSum f w (t + 1) = winSum f w t - f t + f (t + w) := by
  induction w with
  | zero =>
    simp only [winSum, Nat.add_zero]
    omega
  | succ n ih =>
    have h : t + 1 + n = t + (n + 1) := by omega
    simp only [winSum, ih, h]
    omega

/-- Actual margin of the width-`w` window starting at `t`. -/
def winMargin (a : Nat → Int) (w t : Nat) : Int :=
  margin (w : Int) (winSum a w t) (winSum (fun i => a i * a i) w t)

/-- Part 1 specialised to real windows: `x = a t` leaves, `y = a (t+w)` enters. -/
theorem win_step (a : Nat → Int) (w t : Nat) :
    winMargin a w (t + 1) - winMargin a w t =
      (a (t + w) - a t) *
        ((w : Int) * (a (t + w) + a t) - 2 * winSum a w t - (a (t + w) - a t)) := by
  unfold winMargin
  exact margin_step (w : Int) _ _ (a t) (a (t + w)) _ _
    (winSum_succ a w t) (winSum_succ (fun i => a i * a i) w t)

/-- On an interval of 5 steps `t0, ..., t0+4` where the outgoing sample `a (t0+j)` and
the incoming sample `a (t0+j+w)` are affine in the local step `j`, the actual moving
margin has vanishing fifth forward difference at `t0`. -/
theorem fifth_difference_zero (a : Nat → Int) (w t0 : Nat) (x0 p y0 q : Int)
    (hx : ∀ j : Nat, j < 5 → a (t0 + j) = x0 + j * p)
    (hy : ∀ j : Nat, j < 5 → a (t0 + j + w) = y0 + j * q) :
    fd5 (winMargin a w) t0 = 0 := by
  have key := fifth_diff_of_affine (w : Int)
    (fun j => winSum a w (t0 + j))
    (fun j => winSum (fun i => a i * a i) w (t0 + j))
    (fun j => a (t0 + j))
    (fun j => a (t0 + j + w)) x0 p y0 q
    (fun j _ => winSum_succ a w (t0 + j))
    (fun j _ => winSum_succ (fun i => a i * a i) w (t0 + j))
    hx hy
  unfold fd5 winMargin
  exact key

/-- Any candidate whose fifth differences vanish and whose initial five
values match must agree at every position of the piece, including short pieces. -/
theorem five_determine (f g : Nat → Int) (n : Nat)
    (hf : ∀ t, t+5 < n → fd5 f t = 0)
    (hg : ∀ t, t+5 < n → fd5 g t = 0)
    (seed : ∀ i, i < 5 → i < n → f i = g i) :
    ∀ i, i < n → f i = g i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    by_cases small : i < 5
    · exact seed i small hi
    let t := i-5
    have pos : t+5 = i := by unfold t; omega
    have h := hf t (by omega)
    have k := hg t (by omega)
    unfold fd5 at h k
    rw [pos, ih (t+4) (by omega) (by omega), ih (t+3) (by omega) (by omega),
      ih (t+2) (by omega) (by omega), ih (t+1) (by omega) (by omega),
      ih t (by omega) (by omega)] at h
    rw [pos] at k
    omega

/-- As both endpoints slide within their affine runs, the first five
window margins determine the whole piece. Its interior samples are arbitrary. -/
theorem exact_recovery (a : Nat → Int) (w t0 n : Nat) (g : Nat → Int)
    (affine : ∀ t, t+5 < n → ∃ x p y q : Int,
      (∀ j : Nat, j < 5 → a (t0+t+j) = x + j*p) ∧
      (∀ j : Nat, j < 5 → a (t0+t+j+w) = y + j*q))
    (hg : ∀ t, t+5 < n → fd5 g t = 0)
    (seed : ∀ i, i < 5 → i < n → winMargin a w (t0+i) = g i) :
    ∀ i, i < n → winMargin a w (t0+i) = g i := by
  apply five_determine (fun i => winMargin a w (t0+i)) g n _ hg seed
  intro t ht
  obtain ⟨x,p,y,q,hx,hy⟩ := affine t ht
  simpa only [fd5,Nat.add_assoc] using fifth_difference_zero a w (t0+t) x p y q hx hy

#print axioms MovingVariance.win_step
#print axioms MovingVariance.fifth_difference_zero
#print axioms MovingVariance.exact_recovery
end MovingVariance
