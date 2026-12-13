import RegisterBridge

/-! Deterministic approximate sum using one cyclic register. Sender i only
    sees x i. All arithmetic counts below are natural numbers in word units. -/
namespace DetUpper
open Counting

/-- Only indices less than t are read; the observation belongs to Z/MZ. -/
def Works (t n D M : Nat) (enc : Nat → Nat → Nat) (dec : Nat → Nat) : Prop :=
  ∀ x : Nat → Nat, (∀ i, i < t → x i ≤ n) →
    let y := dec ((count t (fun i => enc i (x i))) % M)
    count t x ≤ y + D ∧ y ≤ count t x + D

def step (a u v i : Nat) := if i < a then u else v

private theorem step_sum (t a u v : Nat) : count t (step a u v) =
    min t a * u + (t - a)*v := by
  induction t with
  | zero => simp [count]
  | succ t ih =>
    rw [count, ih]
    by_cases h : t < a
    · simp only [step, if_pos h, Nat.min_eq_left (by omega : t ≤ a),
        Nat.min_eq_left (by omega : t+1 ≤ a), Nat.sub_eq_zero_of_le (by omega : t ≤ a),
        Nat.sub_eq_zero_of_le (by omega : t+1 ≤ a), Nat.zero_mul, Nat.add_zero, Nat.succ_mul]
    · simp only [step, if_neg h, Nat.min_eq_right (by omega : a ≤ t),
        Nat.min_eq_right (by omega : a ≤ t+1)]
      rw [show t+1-a = (t-a)+1 by omega, Nat.succ_mul]
      omega

/-- First a senders use a floor quantizer; remaining senders contribute zero. -/
def code (a g i v : Nat) := if i < a then v/g else 0

theorem padded_protocol (t n D a g : Nat) (ha : a ≤ t) (hg : 0 < g)
    (herr : a*(g-1) + (t-a)*n ≤ 2*D) :
    ∀ M, a*(n/g)+1 ≤ M → Works t n D M (code a g)
      (fun y => g*y + (a*(g-1) + (t-a)*n)/2) := by
  intro M fit x hx
  let z := fun i => code a g i (x i)
  have size := mono t z (step a (n/g) 0) (by
    intro i hi
    by_cases active : i < a
    · simp only [z, code, step, if_pos active]
      exact (Nat.le_div_iff_mul_le hg).mpr
        (Nat.le_trans (Nat.div_mul_le_self (x i) g) (hx i hi))
    · simp [z, code, step, active])
  rw [step_sum, Nat.min_eq_right ha, Nat.mul_zero, Nat.add_zero] at size
  have lo := mono t (fun i => g*z i) x (by
    intro i _
    by_cases active : i < a
    · simpa [z, code, active] using Nat.mul_div_le (x i) g
    · simp [z, code, active])
  have hi := mono t x (fun i => g*z i + step a (g-1) n i) (by
    intro i hi
    by_cases active : i < a
    · simp only [z, code, step, if_pos active]
      have := Nat.div_add_mod (x i) g
      have := Nat.mod_lt (x i) hg
      omega
    · simpa [z, code, step, active] using hx i hi)
  rw [scale] at lo
  rw [add, scale, step_sum, Nat.min_eq_right ha] at hi
  change count t x ≤ g*((count t z) % M) + _ + D ∧
    g*((count t z) % M) + _ ≤ count t x + D
  rw [Nat.mod_eq_of_lt (by omega : count t z < M)]
  omega

theorem floor_protocol (t n D a g : Nat) (ha : a ≤ t) (hg : 0 < g)
    (herr : a*(g-1) + (t-a)*n ≤ 2*D) :
    Works t n D (a*(n/g)+1) (code a g)
      (fun y => g*y + (a*(g-1) + (t-a)*n)/2) :=
  padded_protocol t n D a g ha hg herr _ (Nat.le_refl _)

private theorem fine (t n D : Nat) (ht : 0 < t) (h : 4*D ≤ t*n) :
    let g := 2*D/t + 1
    t*(g-1) ≤ 2*D ∧
    t*(n/g)*(t+2*D) ≤ 4*t*(t*n-2*D) + (t+2*D) := by
  intro g
  have spent := Nat.mul_div_le (2*D) t
  have rem := Nat.mod_lt (2*D) ht
  have decomposition := Nat.div_add_mod (2*D) t
  have wid : t+2*D ≤ 2*(t*g) := by
    unfold g
    rw [Nat.mul_add, Nat.mul_one]
    omega
  constructor
  · simpa [g] using spent
  have q := Nat.div_mul_le_self n g
  calc
    _ ≤ (t*(n/g))*(2*(t*g)) := Nat.mul_le_mul_left _ wid
    _ = 2*(t*(t*((n/g)*g))) := by ac_rfl
    _ ≤ 2*(t*(t*n)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ q))
    _ ≤ 2*(t*(2*(t*n-2*D))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    _ = 4*t*(t*n-2*D) := by
      change _ = (2*2)*t*(t*n-2*D)
      ac_rfl
    _ ≤ _ := by simp only [Nat.mul_assoc]; omega

private theorem coarse (t n D : Nat) (h : t*n ≤ 4*D)
    (needed : 2*D < t*n) :
    ∃ a g : Nat, a ≤ t ∧ 0 < g ∧ a*(g-1)+(t-a)*n ≤ 2*D ∧
      a*(n/g)*(t+2*D) ≤ 4*t*(t*n-2*D) + (t+2*D) := by
  have hn : 0 < n := by
    cases n with
    | zero => simp at needed
    | succ n => exact Nat.zero_lt_succ _
  let gap := t*n-2*D
  let k := n - n/2
  let g := n/2 + 1
  let a := min t (gap/k+1)
  have gpos : 0 < g := by unfold g; omega
  have kpos : 0 < k := by unfold k; omega
  have nbound : n ≤ 2*k := by unfold k; omega
  have nbound' : t*n ≤ 2*(t*k) := by
    calc t*n ≤ t*(2*k) := Nat.mul_le_mul_left _ nbound
         _ = _ := by ac_rfl
  have gapbound : gap ≤ t*k := by unfold gap; omega
  have rounded : gap ≤ (gap/k+1)*k := by
    have id := Nat.mod_add_div gap k
    have rem := Nat.mod_lt gap kpos
    rw [Nat.succ_mul, Nat.mul_comm (gap/k) k]
    omega
  have ha : a ≤ t := Nat.min_le_left _ _
  have paid : gap ≤ a*k := by
    unfold a
    by_cases short : t ≤ gap/k+1
    · rw [Nat.min_eq_left short]; exact gapbound
    · rw [Nat.min_eq_right (by omega : gap/k+1 ≤ t)]; exact rounded
  have balance : a*(g-1)+(t-a)*n + a*k = t*n := by
    calc
      _ = a*((g-1)+k)+(t-a)*n := by rw [Nat.mul_add]; omega
      _ = a*n+(t-a)*n := by rw [show (g-1)+k=n by unfold g k; omega]
      _ = t*n := by rw [← Nat.add_mul, show a+(t-a)=t by omega]
  have rem : a*(g-1)+(t-a)*n ≤ 2*D := by unfold gap at paid; omega
  refine ⟨a, g, ha, gpos, rem, ?_⟩
  have one : n/g ≤ 1 := by
    have : n/g < 2 := (Nat.div_lt_iff_lt_mul gpos).mpr (by unfold g; omega)
    omega
  have cost : a*(n/g) ≤ gap/k+1 := by
    have small := Nat.mul_le_mul_left a one
    rw [Nat.mul_one] at small
    exact Nat.le_trans small (Nat.min_le_right _ _)
  have tbound : t ≤ t*n := by
    simpa using Nat.mul_le_mul_left t (show 1 ≤ n by omega)
  have width : t+2*D ≤ 4*(t*k) := by omega
  have core : (gap/k)*(t+2*D) ≤ 4*(t*gap) := by
    calc
      _ ≤ (gap/k)*(4*(t*k)) := Nat.mul_le_mul_left _ width
      _ = 4*(t*((gap/k)*k)) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.div_mul_le_self gap k))
  calc
    _ ≤ (gap/k+1)*(t+2*D) := Nat.mul_le_mul_right _ cost
    _ = (gap/k)*(t+2*D)+(t+2*D) := by rw [Nat.succ_mul]
    _ ≤ 4*(t*gap)+(t+2*D) := Nat.add_le_add_right core _
    _ = _ := by change _ = 4*t*gap+(t+2*D); rw [Nat.mul_assoc]

/-- Simultaneous worst-case precision and register capacity, for all t≥1. -/
theorem upper (t n D : Nat) (ht : 0 < t) :
    ∃ M : Nat, 0 < M ∧ ∃ enc : Nat → Nat → Nat, ∃ dec : Nat → Nat,
      Works t n D M enc dec ∧
      (M-1)*(t+2*D) ≤ 4*t*(t*n-2*D) + (t+2*D) := by
  have plans : ∃ a g : Nat, a ≤ t ∧ 0 < g ∧ a*(g-1)+(t-a)*n ≤ 2*D ∧
      a*(n/g)*(t+2*D) ≤ 4*t*(t*n-2*D) + (t+2*D) := by
    by_cases trivial : t*n ≤ 2*D
    · refine ⟨0, 1, by omega, by omega, ?_, by simp⟩
      simpa using trivial
    by_cases small : 4*D ≤ t*n
    · obtain ⟨prec, bound⟩ := fine t n D ht small
      exact ⟨t, 2*D/t+1, by omega, Nat.zero_lt_succ _, by simpa using prec, bound⟩
    exact coarse t n D (by omega) (by omega)
  obtain ⟨a,g,ha,hg,err,capacity⟩ := plans
  exact ⟨a*(n/g)+1, by omega, code a g, _, floor_protocol t n D a g ha hg err,
    by simpa using capacity⟩

#print axioms floor_protocol
#print axioms upper

/-- An actual finite cyclic group, its exact order, local symbols in that
    group, and a decoder on group elements. The same M meets both bounds. -/
theorem cyclic_upper (t n D : Nat) (ht : 0 < t) :
    ∃ M : Nat, 0 < M ∧ ∃ group : UniqueSum.Group (Fin M), group.elems.length = M ∧
      ∃ enc : Nat → Nat → Fin M, ∃ dec : Fin M → Nat,
        (∀ x : Nat → Nat, (∀ i, i < t → x i ≤ n) →
          let y := dec (@RegisterBridge.accum (Fin M) group.toAdd group.toZero t
            (fun i => enc i (x i)))
          count t x ≤ y+D ∧ y ≤ count t x+D) ∧
        (M-1)*(t+2*D) ≤ 4*t*(t*n-2*D) + (t+2*D) := by
  obtain ⟨M, pos, enc, dec, works, bound⟩ := upper t n D ht
  letI : NeZero M := ⟨Nat.ne_of_gt pos⟩
  refine ⟨M, pos, RegisterBridge.cyclicGroup M, RegisterBridge.order M,
    fun i v => Fin.ofNat' M (enc i v), fun m => dec m.val, ?_, bound⟩
  intro x hx
  change count t x ≤ dec (RegisterBridge.accum t (fun i => Fin.ofNat' M (enc i (x i)))).val + D ∧
    dec (RegisterBridge.accum t (fun i => Fin.ofNat' M (enc i (x i)))).val ≤ count t x + D
  rw [RegisterBridge.accum_val]
  exact works x hx

#print axioms cyclic_upper
end DetUpper

#print axioms DetUpper.padded_protocol
