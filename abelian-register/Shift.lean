import TwoBit

/-! A sender uses a fixed right shift; the decoder uses the matching left
    shift and a constant offset. This first bound is sharpened to w+2 in ExactCoarse. -/
namespace Shift

def encode (a r i x : Nat) := if i < a then x >>> r else 0

def decode (t n a r y : Nat) :=
  (y <<< r) + (a*(2^r-1)+(t-a)*n)/2

theorem padded (t n D a r N : Nat) (ha : a ≤ t)
    (err : a*(2^r-1)+(t-a)*n ≤ 2*D) (cap : a*(n/2^r)+1 ≤ N) :
    DetUpper.Works t n D N (encode a r) (decode t n a r) := by
  have enc : encode a r = DetUpper.code a (2^r) := by
    funext i v
    simp [encode, DetUpper.code, Nat.shiftRight_eq_div_pow]
  have dec : decode t n a r = fun y => 2^r*y + (a*(2^r-1)+(t-a)*n)/2 := by
    funext y
    simp [decode, Nat.shiftLeft_eq, Nat.mul_comm y]
  rw [enc,dec]
  exact DetUpper.padded_protocol t n D a (2^r) ha (Nat.two_pow_pos _) err N cap

/-- Rounding a nontrivial quantizer down to a dyadic step costs at most
    three times as many levels per active sender. -/
theorem levels (n s g : Nat) (hs : 0<s) (hg : 0<g) (upper : g < 2*s)
    (active : g ≤ n) : n/s ≤ 3*(n/g) := by
  have qpos : 1 ≤ n/g := (Nat.le_div_iff_mul_le hg).mpr (by simpa using active)
  have rem := Nat.mod_lt n hg
  have identity := Nat.div_add_mod n g
  have under : n < (n/g+1)*g := by
    rw [Nat.succ_mul, Nat.mul_comm (n/g) g]
    omega
  have top := Nat.mul_le_mul_left (n/g+1) (show g ≤ 2*s by omega)
  have cap : n/s < 2*(n/g+1) := (Nat.div_lt_iff_lt_mul hs).mpr (by
    rw [Nat.mul_left_comm (n/g+1) 2, ← Nat.mul_assoc] at top
    omega)
  omega

/-- The only change of active set is the all-zero-code case n < g.
    Round g to its actual leading power of two in both branches. -/
theorem round_params (t n D a g : Nat) (ha : a ≤ t) (hg : 0<g)
    (err : a*(g-1)+(t-a)*n ≤ 2*D) :
    let r := Nat.log2 g
    let b := if n<g then 0 else a
    2^r ≤ g ∧ g < 2^(r+1) ∧ b ≤ t ∧
    b*(n/2^r)+1 ≤ 3*(a*(n/g)+1) ∧ b*(2^r-1)+(t-b)*n ≤ 2*D := by
  intro r b
  have lo : 2^r ≤ g := Nat.log2_self_le (Nat.ne_of_gt hg)
  have hi : g < 2^(r+1) := Nat.lt_log2_self
  refine ⟨lo, hi, ?_⟩
  by_cases zero : n < g
  · have reduction := Nat.mul_le_mul_left a (show n ≤ g-1 by omega)
    have whole : t*n = a*n+(t-a)*n := by
      rw [← Nat.add_mul, show a+(t-a)=t by omega]
    simp only [b, if_pos zero, Nat.zero_mul, Nat.sub_zero, Nat.zero_add]
    omega
  · have rounded := levels n (2^r) g (Nat.two_pow_pos _) hg
      (by simpa [Nat.pow_succ, Nat.mul_comm] using hi) (by omega)
    have pr := Nat.mul_le_mul_left a rounded
    rw [Nat.mul_left_comm a 3] at pr
    have save := Nat.mul_le_mul_left a (show 2^r-1 ≤ g-1 by omega)
    simp only [b, if_neg zero]
    exact ⟨ha, by omega, by omega⟩

theorem dyadic (t n D k : Nat) (grid : TwoBit.Grid t n D k) :
    ∃ a r, a ≤ t ∧ a*(n/2^r)+1 ≤ 3*k ∧
      ∀ N, a*(n/2^r)+1 ≤ N → DetUpper.Works t n D N (encode a r) (decode t n a r) := by
  obtain ⟨_,a,g,ha,hg,rfl,err,_⟩ := grid
  obtain ⟨_,_,size,levelsBound,roundErr⟩ := round_params t n D a g ha hg err
  let b := if n<g then 0 else a
  let r := Nat.log2 g
  refine ⟨b,r,size,levelsBound,?_⟩
  intro N cap
  exact padded t n D b r N size roundErr cap

/-- A bit-shift implementation, with the entire modular accumulator
    at most four bits wider than any feasible finite abelian-group register. -/
theorem hardware (t n D M w : Nat) (ht : 0<t) (h : Register.Feasible t n D M)
    (fits : M ≤ 2^w) :
    ∃ a r, a ≤ t ∧ a*(n >>> r) < 2^(w+4) ∧
      DetUpper.Works t n D (2^(w+4)) (encode a r) (decode t n a r) := by
  obtain ⟨k,grid,_,optimal⟩ := TwoBit.universal t n D ht
  obtain ⟨a,r,ha,levelsBound,works⟩ := dyadic t n D k grid
  have u := optimal M h
  have p : 2^(w+4) = 16*(2^w) := by rw [Nat.pow_add,Nat.mul_comm]
  have cap : a*(n/2^r)+1 ≤ 2^(w+4) := by rw [p]; omega
  exact ⟨a,r,ha,by rw [Nat.shiftRight_eq_div_pow]; omega,works _ cap⟩

#print axioms levels
#print axioms round_params
#print axioms dyadic
#print axioms hardware

/-- In the fine-error regime the dyadic register can be bounded directly
    against the additive lower bound, without paying a separate rounding factor. -/
private theorem fine (t n D M : Nat) (ht : 0<t) (small : 4*D ≤ t*n)
    (h : Register.Feasible t n D M) :
    ∃ r, t*(n/2^r)+1 ≤ 8*M ∧ t*(2^r-1) ≤ 2*D := by
  let g := 2*D/t+1
  let r := g.log2
  let s := 2^r
  have gp : 0<g := Nat.zero_lt_succ _
  have sp : 0<s := Nat.two_pow_pos _
  have lo : s ≤ g := Nat.log2_self_le (Nat.ne_of_gt gp)
  have beyond : g < 2*s := by
    have hi : g < 2^(r+1) := Nat.lt_log2_self
    simpa [s, Nat.pow_succ, Nat.mul_comm] using hi
  have narrow : t+2*D ≤ 2*(t*s) := by
    have prod := Nat.mul_le_mul_left t (show g+1 ≤ 2*s by omega)
    have nxt : 2*D < t*g := by
      have := Nat.div_add_mod (2*D) t
      have := Nat.mod_lt (2*D) ht
      unfold g
      rw [Nat.mul_add,Nat.mul_one]
      omega
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm t 2] at prod
    omega
  have mass := Nat.mul_le_mul_left t (show t*n ≤ 2*(t*n-2*D) by omega)
  rw [Nat.mul_left_comm t 2] at mass
  have lower := Register.fits h
  have lifted := Nat.mul_le_mul_left (2*(M-1)) narrow
  have square : t*(t*n) ≤ 8*(M-1)*(t*s) := by
    rw [show 2*(M-1)*(2*(t*s)) = 4*(M-1)*(t*s) by
      change _ = (2*2)*(M-1)*(t*s); ac_rfl] at lifted
    rw [Nat.mul_assoc 8]
    rw [Nat.mul_assoc 4] at lifted
    omega
  have fit : t*(n/s) ≤ 8*(M-1) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos ht sp : 0<t*s)
    calc t*(n/s)*(t*s) = t*(t*((n/s)*s)) := by ac_rfl
         _ ≤ t*(t*n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.div_mul_le_self n s))
         _ ≤ _ := square
  have enough := Register.nonempty h
  refine ⟨r, by change t*(n/s)+1 ≤ 8*M; omega, ?_⟩
  exact Nat.le_trans (Nat.mul_le_mul_left t (show s-1 ≤ (2*D)/t by unfold g at lo; omega))
    (Nat.mul_div_le (2*D) t)

/-- Three guard bits suffice when the dyadic choice is made for the
    error regime of the instance. Both shifts are constant for a protocol. -/
theorem hardware_three (t n D M w : Nat) (ht : 0<t) (h : Register.Feasible t n D M)
    (fits : M ≤ 2^w) :
    ∃ a r, a ≤ t ∧ a*(n >>> r) < 2^(w+3) ∧
      DetUpper.Works t n D (2^(w+3)) (encode a r) (decode t n a r) := by
  have p : 2^(w+3) = 8*(2^w) := by rw [Nat.pow_add,Nat.mul_comm]
  by_cases trivial : t*n ≤ 2*D
  · have cap : 0*(n/2^0)+1 ≤ 2^(w+3) := by simp; exact Nat.two_pow_pos _
    exact ⟨0,0,by omega,by simp; exact Nat.two_pow_pos _,
      padded t n D 0 0 _ (by omega) (by simpa using trivial) cap⟩
  by_cases small : 4*D ≤ t*n
  · obtain ⟨r,cap,err⟩ := fine t n D M ht small h
    have lt : t*(n/2^r)+1 ≤ 2^(w+3) := by rw [p]; omega
    exact ⟨t,r,by omega,by rw [Nat.shiftRight_eq_div_pow]; omega,
      padded t n D t r _ (by omega) (by simpa using err) lt⟩
  obtain ⟨k,grid,better⟩ := TwoBit.coarse t n D (by omega) (by omega)
  obtain ⟨a,r,ha,bound,ok⟩ := dyadic t n D k grid
  have u := better M h
  have cap : a*(n/2^r)+1 ≤ 2^(w+3) := by rw [p]; omega
  exact ⟨a,r,ha,by rw [Nat.shiftRight_eq_div_pow]; omega,ok _ cap⟩

#print axioms hardware_three
end Shift
