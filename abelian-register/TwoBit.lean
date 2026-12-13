import RegisterSharp
namespace TwoBit
open Register

def Grid (t n D k : Nat) : Prop :=
  0 < k ∧ ∃ a g, a ≤ t ∧ 0 < g ∧ k=a*(n/g)+1 ∧
    a*(g-1)+(t-a)*n ≤ 2*D ∧
    ∀ N, k ≤ N → DetUpper.Works t n D N (DetUpper.code a g)
      (fun y => g*y+(a*(g-1)+(t-a)*n)/2)

theorem toCyclic {t n D k : Nat} (h : Grid t n D k) : Cyclic t n D k := by
  obtain ⟨pos,a,g,_,_,_,_,ok⟩ := h
  exact ⟨pos,_,_,ok k (Nat.le_refl _)⟩

theorem grid (t n D a g : Nat) (ha : a ≤ t) (hg : 0<g)
    (he : a*(g-1)+(t-a)*n ≤ 2*D) : Grid t n D (a*(n/g)+1) :=
  ⟨by omega,a,g,ha,hg,rfl,he,DetUpper.padded_protocol t n D a g ha hg he⟩

theorem fine (t n D M g : Nat) (h : Feasible t n D M)
    (gp : 0<g) (allowed : 4*D ≤ t*n) (next : 2*D<t*g)
    (s : 4*t*(t*n-2*D) ≤ 4*(M-1)*(t+2*D)+t*(t*n))
    (a : n<4*g → t*n ≤ (M-1)*g+4*D) :
    t*(n/g)+1 ≤ 4*M := by
  by_cases large : 4*g ≤ n
  · have fixed := Nat.mul_le_mul_left t large
    rw [Nat.mul_left_comm t 4] at fixed
    have low : 3*(t*n) ≤ 4*(t*n-2*D) := by omega
    have lt := Nat.mul_le_mul_left t low
    rw [Nat.mul_left_comm t 3, Nat.mul_left_comm t 4,← Nat.mul_assoc 4] at lt
    have cap : t*(t*n) ≤ 2*((M-1)*(t+2*D)) := by
      rw [Nat.mul_assoc 4 (M-1)] at s
      omega
    have price : t+2*D ≤ 2*(t*g) := by
      have u := Nat.mul_le_mul_left t gp
      rw [Nat.mul_one] at u
      omega
    have z := Nat.mul_le_mul_left (t*(n/g)) price
    have u : t*(n/g)*(2*(t*g)) ≤ 2*(t*(t*n)) := by
      rw [show t*(n/g)*(2*(t*g)) = 2*(t*(t*((n/g)*g))) by ac_rfl]
      exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left t
        (Nat.mul_le_mul_left t (Nat.div_mul_le_self _ _)))
    have tt : 0<t+2*D := by
      by_cases w : t=0
      · simp [w] at next
      · omega
    have target : t*(n/g) ≤ 4*(M-1) := by
      apply Nat.le_of_mul_le_mul_right _ tt
      rw [Nat.mul_assoc 4]
      omega
    have := nonempty h
    omega
  have c := a (by omega)
  have few : n/g < 4 := (Nat.div_lt_iff_lt_mul gp).mpr (by omega : n<4*g)
  by_cases hi : 3*g ≤ n
  · have le := Nat.mul_le_mul_left t hi
    rw [Nat.mul_left_comm t 3] at le
    have m : t ≤ M-1 := Nat.le_of_mul_le_mul_right (by omega : t*g ≤ (M-1)*g) gp
    have k := Nat.mul_le_mul_left t (show n/g ≤ 3 by omega)
    rw [Nat.mul_comm t 3] at k
    have := nonempty h
    omega
  · have two : n/g < 3 := (Nat.div_lt_iff_lt_mul gp).mpr (by omega)
    have k := Nat.mul_le_mul_left t (show n/g ≤ 2 by omega)
    rw [Nat.mul_comm t 2] at k
    have u := (cover h).1
    rw [Nat.mul_comm n] at u
    have := nonempty h
    by_cases nil : n=0
    · simp [nil]; omega
    have nn : 0<n := by omega
    have m : t ≤ 2*(M-1) := by
      apply Nat.le_of_mul_le_mul_right _ nn
      rw [Nat.mul_assoc 2]
      omega
    omega

theorem coarse (t n D : Nat) (h : t*n ≤ 4*D) (needed : 2*D < t*n) :
    ∃ k, Grid t n D k ∧ ∀ M, Feasible t n D M → k ≤ 2*M := by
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
  refine ⟨_,grid t n D a g ha gpos rem,?_⟩
  intro M hm
  have one : n/g ≤ 1 := by
    have : n/g < 2 := (Nat.div_lt_iff_lt_mul gpos).mpr (by unfold g; omega)
    omega
  have cost : a*(n/g) ≤ gap/k+1 := by
    have small := Nat.mul_le_mul_left a one
    rw [Nat.mul_one] at small
    exact Nat.le_trans small (Nat.min_le_right _ _)
  have v := (cover hm).1
  have cap := Nat.mul_le_mul_right (M-1) nbound
  rw [Nat.mul_right_comm 2] at cap
  have ok : gap/k ≤ 2*(M-1) := by
    apply Nat.le_of_mul_le_mul_right _ kpos
    have := Nat.div_mul_le_self gap k
    unfold gap at *
    omega
  have := nonempty hm
  omega

/-- Universal replacement: one floor code, at most two extra bits. -/
theorem universal (t n D : Nat) (ht : 0<t) :
    ∃ k, Grid t n D k ∧ Feasible t n D k ∧
      ∀ M, Feasible t n D M → k ≤ 4*M := by
  suffices ∃ k, Grid t n D k ∧ ∀ M, Feasible t n D M → k ≤ 4*M by
    obtain ⟨k,h,g⟩ := this
    exact ⟨k,h,implements (toCyclic h),g⟩
  by_cases trivial : t*n ≤ 2*D
  · refine ⟨_,grid t n D 0 1 (by omega) (by omega) (by simpa),?_⟩
    intro M h
    have := nonempty h
    simp; omega
  by_cases small : 4*D ≤ t*n
  · let g := 2*D/t+1
    have gp : 0<g := Nat.zero_lt_succ _
    have paid := Nat.mul_div_le (2*D) t
    have nxt : 2*D<t*g := by
      have := Nat.div_add_mod (2*D) t
      have := Nat.mod_lt (2*D) ht
      unfold g
      rw [Nat.mul_add,Nat.mul_one]
      omega
    refine ⟨_,grid t n D t g (by omega) gp (by simpa [g] using paid),?_⟩
    intro M h
    exact fine t n D M g h gp small nxt (RegisterSharp.smooth _ _ _ _ ht h)
      (RegisterSharp.narrow _ _ _ _ _ ht h gp)
  obtain ⟨k,h,f⟩ := coarse t n D (by omega) (by omega)
  exact ⟨k,h,fun M good => by have := f M good; omega⟩

theorem width (t n D : Nat) (ht : 0<t) :
    ∃ k, Grid t n D k ∧ ∀ M w, Feasible t n D M → M ≤ 2^w → k ≤ 2^(w+2) := by
  obtain ⟨k,h,_,sim⟩ := universal t n D ht
  refine ⟨k,h,?_⟩
  intro M w good fitsM
  rw [Nat.pow_add,Nat.mul_comm]
  exact Nat.le_trans (sim M good) (Nat.mul_le_mul_left 4 fitsM)

#print axioms universal
#print axioms width

/-- A binary adder with at most w+2 bits works whenever w bits suffice
    in any finite abelian group. Includes the actual encoder and decoder. -/
theorem hardware (t n D M w : Nat) (ht : 0<t) (h : Feasible t n D M) (lim : M ≤ 2^w) :
    ∃ a g, a ≤ t ∧ 0<g ∧ a*(n/g) < 2^(w+2) ∧
      DetUpper.Works t n D (2^(w+2)) (DetUpper.code a g)
        (fun y => g*y + (a*(g-1)+(t-a)*n)/2) := by
  obtain ⟨k,⟨_,a,g,ha,hg,rfl,_,ok⟩,sim⟩ := width t n D ht
  have e := sim M w h lim
  exact ⟨a,g,ha,hg,by omega,ok _ e⟩

#print axioms hardware

end TwoBit
