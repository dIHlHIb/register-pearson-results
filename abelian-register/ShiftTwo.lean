import Shift

/-! A quotient-budget certificate yields a dyadic single-register
    implementation at most two bits wider than the original register. -/
namespace ShiftTwo
open Counting

private theorem localCover (n r : Nat) :
    n ≤ r+(n-n/2)*(n/(r+1)) := by
  let q := n/(r+1)
  have top : n < (q+1)*(r+1) :=
    (Nat.div_lt_iff_lt_mul (Nat.zero_lt_succ r)).mp (Nat.lt_succ_self q)
  change n ≤ r+(n-n/2)*q
  by_cases zero : q=0
  · rw [zero] at top ⊢; omega
  by_cases one : q=1
  · rw [one] at top ⊢; omega
  have positive : 0<q := Nat.pos_of_ne_zero zero
  have paid := Nat.mul_le_mul_left (n-n/2) (show 2 ≤ q by omega)
  omega

private theorem cover (t n D M : Nat) (r : RegisterLower.Inputs)
    (spent : count t r ≤ 2*D)
    (cap : count t (fun i => n/(r i+1)) ≤ M-1) :
    t*n ≤ 2*D+(n-n/2)*(M-1) := by
  have total := mono t (fun _ => n) (fun i => r i + (n-n/2)*(n/(r i+1)))
    fun i _ => localCover n (r i)
  rw [const,add,scale] at total
  exact Nat.le_trans total (Nat.add_le_add spent (Nat.mul_le_mul_left _ cap))

private theorem localFine (n s l r : Nat) (levels : l*s ≤ n) :
    4*s*l ≤ (4*s)*(n/(r+1)+1) + l*(r+1) := by
  let q := n/(r+1)
  let x := r+1
  have top : n < (q+1)*x :=
    (Nat.div_lt_iff_lt_mul (Nat.zero_lt_succ r)).mp (Nat.lt_succ_self q)
  have pay := Nat.mul_le_mul_left (4*s*l) (Nat.le_trans levels (Nat.le_of_lt top))
  have squared : (2*s*l)*(2*s*l) ≤ ((4*s)*(q+1))*(l*x) := by
    calc (2*s*l)*(2*s*l) = (4*s*l)*(l*s) := by change _ = ((2*2)*s*l)*(l*s); ac_rfl
         _ ≤ (4*s*l)*((q+1)*x) := pay
         _ = _ := by ac_rfl
  have am := RegisterLower.am _ _ _ squared
  change 4*s*l ≤ (4*s)*(q+1)+l*x
  rwa [show 2*(2*s*l)=4*s*l by change _ = (2*2)*s*l; ac_rfl] at am

private theorem many (t n D M s l : Nat) (sp : 0<s) (levels : l*s ≤ n) (large : 4≤l)
    (narrow : t+2*D ≤ 2*(t*s)) (r : RegisterLower.Inputs) (spent : count t r ≤ 2*D)
    (cap : count t (fun i => n/(r i+1)) ≤ M-1) : t*l ≤ 4*(M-1) := by
  let q := fun i => n/(r i+1)
  have sum := mono t (fun _ => 4*s*l) (fun i => (4*s)*(q i+1) + l*(r i+1))
    fun i _ => localFine n s l (r i) levels
  rw [const,add,scale,add,const,Nat.mul_one,scale,add,const,Nat.mul_one] at sum
  have cnt := Nat.mul_le_mul_left l (show count t r+t ≤ 2*(t*s) by omega)
  have size := Nat.mul_le_mul_left (4*s) (Nat.add_le_add_right cap t)
  change (4*s)*(count t q+t) ≤ (4*s)*(M-1+t) at size
  have pre : t*(4*s*l) ≤ (4*s)*(M-1+t) + l*(2*(t*s)) :=
    Nat.le_trans sum (Nat.add_le_add size cnt)
  have reduced : 4*(t*l) ≤ 4*(M-1+t)+2*(t*l) := by
    apply Nat.le_of_mul_le_mul_right _ sp
    rw [Nat.add_mul]
    calc 4*(t*l)*s = t*(4*s*l) := by ac_rfl
         _ ≤ _ := pre
         _ = _ := by congr 1 <;> ac_rfl
  have enough := Nat.mul_le_mul_left t large
  rw [Nat.mul_comm t 4] at enough
  omega

private theorem few (t n D M l : Nat) (small : 4*D ≤ t*n) (covering : t*n ≤ 2*D+(n-n/2)*(M-1))
    (levels : l ≤ n) (few : l ≤ 3) : t*l ≤ 4*(M-1) := by
  let k := n-n/2
  have price : t*n ≤ (2*k)*(M-1) := by
    rw [Nat.mul_assoc]; unfold k; omega
  by_cases big : 3≤n
  · have ratio : 3*(2*k) ≤ 4*n := by unfold k; omega
    have max : 3*t ≤ 4*(M-1) := by
      apply Nat.le_of_mul_le_mul_right _ (by omega : 0<n)
      calc 3*t*n = 3*(t*n) := by ac_rfl
           _ ≤ 3*((2*k)*(M-1)) := Nat.mul_le_mul_left 3 price
           _ = (3*(2*k))*(M-1) := by ac_rfl
           _ ≤ (4*n)*(M-1) := Nat.mul_le_mul_right _ ratio
           _ = _ := by ac_rfl
    have := Nat.mul_le_mul_left t few
    rw [Nat.mul_comm t 3] at this
    omega
  · have scale : 2*k ≤ 4 := by unfold k; omega
    exact Nat.le_trans (Nat.mul_le_mul_left t levels)
      (Nat.le_trans price (Nat.mul_le_mul_right _ scale))

private theorem coarse (t n D M : Nat) (hM : 0<M) (high : t*n ≤ 4*D)
    (need : 2*D < t*n) (covering : t*n ≤ 2*D+(n-n/2)*(M-1)) :
    ∃ k, TwoBit.Grid t n D k ∧ k ≤ M := by
  have hn : 0<n := by
    cases n with
    | zero => simp at need
    | succ n => exact Nat.zero_lt_succ _
  let gap := t*n-2*D
  let k := n-n/2
  let g := n/2+1
  let a := (gap-1)/k+1
  have kp : 0<k := by unfold k; omega
  have gp : 0<g := Nat.zero_lt_succ _
  have gapPos : 0<gap := by unfold gap; omega
  have ceil_le (j : Nat) (fund : gap ≤ j*k) : a ≤ j := by
    have small : (gap-1)/k < j := (Nat.div_lt_iff_lt_mul kp).mpr (by omega)
    unfold a; omega
  have avail := Nat.mul_le_mul_left t (show n ≤ 2*k by unfold k; omega)
  rw [Nat.mul_left_comm t 2] at avail
  have ha : a ≤ t := ceil_le t (by unfold gap; omega)
  have cost : a ≤ M-1 := ceil_le (M-1) (by rw [Nat.mul_comm]; unfold gap k; omega)
  have needed : gap ≤ a*k := by
    have lt : gap-1 < ((gap-1)/k+1)*k :=
      (Nat.div_lt_iff_lt_mul kp).mp (Nat.lt_succ_self _)
    unfold a; omega
  have balance : a*(g-1)+(t-a)*n+a*k = t*n := by
    calc
      _ = a*((g-1)+k)+(t-a)*n := by rw [Nat.mul_add]; omega
      _ = a*n+(t-a)*n := by rw [show g-1+k=n by unfold g k; omega]
      _ = t*n := by rw [← Nat.add_mul, show a+(t-a)=t by omega]
  have err : a*(g-1)+(t-a)*n ≤ 2*D := by unfold gap at needed; omega
  have one : n/g ≤ 1 := by
    have : n/g < 2 := (Nat.div_lt_iff_lt_mul gp).mpr (by unfold g; omega)
    omega
  have symbols := Nat.mul_le_mul_left a one
  rw [Nat.mul_one] at symbols
  exact ⟨_,TwoBit.grid t n D a g ha gp err,by omega⟩

/-- If the width-M register supplies the stated quotient certificate, two
    extra bits suffice with only a fixed shift on each active input. -/
theorem hardware (t n D M w : Nat) (ht : 0<t) (h : Register.Feasible t n D M)
    (fits : M ≤ 2^w) (lb : ∃ r : RegisterLower.Inputs, RegisterLower.Fits t n r ∧
      count t r ≤ 2*D ∧ count t (fun i => n/(r i+1)) ≤ M-1) :
    ∃ a r, a ≤ t ∧ a*(n >>> r) < 2^(w+2) ∧
      DetUpper.Works t n D (2^(w+2)) (Shift.encode a r) (Shift.decode t n a r) := by
  have modulus : 2^(w+2) = 4*(2^w) := by rw [Nat.pow_add, Nat.mul_comm]
  have hM := Register.nonempty h
  obtain ⟨z,_,spent,budget⟩ := lb
  have covering := cover t n D M z spent budget
  by_cases trivial : t*n ≤ 2*D
  · have cap : 0*(n/2^0)+1 ≤ 2^(w+2) := by simp; exact Nat.two_pow_pos _
    exact ⟨0,0,by omega,by simp; exact Nat.two_pow_pos _,
      Shift.padded t n D 0 0 _ (by omega) (by simpa using trivial) cap⟩
  by_cases small : 4*D ≤ t*n
  · let g := 2*D/t+1
    let r := g.log2
    let s := 2^r
    let l := n/s
    have gp : 0<g := Nat.zero_lt_succ _
    have sp : 0<s := Nat.two_pow_pos _
    have lo : s ≤ g := Nat.log2_self_le (Nat.ne_of_gt gp)
    have top : g < 2*s := by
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
    have levels : l*s ≤ n := Nat.div_mul_le_self n s
    have cost : t*l ≤ 4*(M-1) := by
      by_cases large : 4 ≤ l
      · exact many t n D M s l sp levels large narrow z spent budget
      · exact few t n D M l small covering (Nat.div_le_self _ _) (by omega)
    have cap : t*(n/2^r)+1 ≤ 2^(w+2) := by change t*l+1 ≤ _; rw [modulus]; omega
    have err := Nat.le_trans (Nat.mul_le_mul_left t (show s-1 ≤ 2*D/t by unfold g at lo; omega))
      (Nat.mul_div_le (2*D) t)
    exact ⟨t,r,by omega,by rw [Nat.shiftRight_eq_div_pow]; omega,
      Shift.padded t n D t r _ (by omega) (by simpa [s] using err) cap⟩
  obtain ⟨k,grid,better⟩ := coarse t n D M hM (by omega) (by omega) covering
  obtain ⟨a,r,ha,bound,ok⟩ := Shift.dyadic t n D k grid
  have cap : a*(n/2^r)+1 ≤ 2^(w+2) := by rw [modulus]; omega
  exact ⟨a,r,ha,by rw [Nat.shiftRight_eq_div_pow]; omega,ok _ cap⟩

#print axioms hardware
end ShiftTwo
