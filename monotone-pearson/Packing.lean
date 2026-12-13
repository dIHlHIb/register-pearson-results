import Std

/-! Filling an exact multiple of four units of energy with integer tent
    packets. Each packet has width eight times its height. -/
namespace Packing

/-- Quarter-energy of a packet. The recurrence avoids rational arithmetic. -/
def coin : Nat → Nat
  | 0 => 0
  | h+1 => coin h + 2*(h*h)+2*h+1

private theorem coin_succ (h : Nat) : coin (h+1)=coin h+2*(h*h)+2*h+1 := rfl

theorem coin_formula (h : Nat) : 3*coin h = 2*h^3+h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [coin]
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.add_mul,
      Nat.mul_add, Nat.mul_one, Nat.mul_assoc] at ih ⊢
    omega

private theorem coin_mono {h k : Nat} (le : h≤k) : coin h ≤ coin k := by
  have := Nat.pow_le_pow_left le 3
  have := coin_formula h
  have := coin_formula k
  omega

private theorem height_le_coin (h : Nat) : h ≤ coin h := by
  induction h with
  | zero => exact Nat.le_refl _
  | succ h ih => rw [coin]; omega

def budget (hs : List Nat) : Nat := (hs.map coin).sum

/-- Before taking h the remaining budget is below the next packet's cost.
    The list itself certifies feasibility of the chosen cost. -/
def Greedy : List Nat → Prop
  | [] => True
  | h::tail => 0<h ∧ budget (h::tail)<coin (h+1) ∧ Greedy tail

private theorem split (h : Nat) (xs : List Nat) :
    budget (h::xs) = coin h + budget xs := rfl

private theorem bracket (u : Nat) : ∃ h, coin h ≤ u ∧ u < coin (h+1) := by
  induction u with
  | zero => exact ⟨0,by decide,by decide⟩
  | succ u ih =>
    obtain ⟨h,lo,hi⟩ := ih
    by_cases same : u+1 < coin (h+1)
    · exact ⟨h,by omega,same⟩
    · refine ⟨h+1,by omega,?_⟩
      rw [coin_succ (h+1)]
      omega

/-- Every integer quarter-budget is filled exactly by a finite greedy list. -/
theorem exists_greedy (u : Nat) : ∃ hs, Greedy hs ∧ budget hs = u := by
  induction u using Nat.strongRecOn with
  | ind u ih =>
    by_cases empty : u=0
    · exact ⟨[],True.intro,by simp [budget,empty]⟩
    obtain ⟨h,lo,hi⟩ := bracket u
    have positive : 0<h := by
      cases h with
      | zero => change u<1 at hi; omega
      | succ h => exact Nat.zero_lt_succ _
    have size := height_le_coin h
    obtain ⟨xs,hx,paid⟩ := ih (u-coin h) (by omega)
    have total : budget (h::xs)=u := by rw [split,paid]; omega
    exact ⟨h::xs,⟨positive,by rw [total]; exact hi,hx⟩,total⟩

/-- The next height is at most half the preceding one once H≥32. -/
theorem halving (H a : Nat) (large : 32≤H)
    (fits : coin H+coin a < coin (H+1)) : 2*a ≤ H := by
  rw [coin_succ H] at fits
  have lin := Nat.mul_le_mul_right H large
  have cubic := Nat.mul_le_mul_right (H*H) large
  have hc : H*(H*H) = H^3 := by simp [Nat.pow_succ, Nat.mul_assoc]
  rw [hc] at cubic
  have ea := coin_formula a
  by_cases small : 2*a≤H
  · exact small
  have strict := Nat.pow_lt_pow_left (show H<2*a by omega) (by decide : 3≠0)
  rw [Nat.mul_pow] at strict
  change H^3 < 8*a^3 at strict
  omega

private theorem sum_le_budget (xs : List Nat) : xs.sum ≤ budget xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons h xs ih =>
    rw [List.sum_cons,split]
    exact Nat.add_le_add (height_le_coin h) ih

private theorem length_le_sum (xs : List Nat) (g : Greedy xs) : xs.length ≤ xs.sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons h xs ih =>
    have hpos := g.1
    have bound := ih g.2.2
    simp only [List.sum_cons, List.length_cons]
    omega

/-- A bound on both the space used and the number of emitted packets. -/
theorem bounds (H : Nat) (tail : List Nat) (g : Greedy (H::tail)) :
    (H::tail).sum ≤ 2*H+21856 ∧ (H::tail).length ≤ H.log2+21856 := by
  induction tail generalizing H with
  | nil => simp; omega
  | cons a xs ih =>
    have sum_le := sum_le_budget (H::a::xs)
    have len_le := length_le_sum (H::a::xs) g
    have before := g.2.1
    by_cases large : 32 ≤ H
    · have fit : coin H+coin a < coin (H+1) := by
        rw [split,split] at before
        omega
      have half := halving H a large fit
      obtain ⟨hs,hn⟩ := ih a g.2.2
      have ap : 0<a := g.2.2.1
      have hp : 0<H := by omega
      have logs : a.log2+1 ≤ H.log2 := (Nat.le_log2 (Nat.ne_of_gt hp)).mpr (by
        have step := Nat.mul_le_mul_left 2 (Nat.log2_self_le (Nat.ne_of_gt ap))
        rw [Nat.pow_succ, Nat.mul_comm (2^a.log2) 2]
        omega)
      simp only [List.sum_cons,List.length_cons] at hs hn ⊢
      omega
    · have limit := coin_mono (show H+1 ≤ 32 by omega)
      have known : coin 32 = 21856 := by decide
      omega

/-- The concrete OV window has room even when the filler starts at 12T.
    The variance hypothesis is the upper half of 3V=4(W³-W). -/
theorem fits (T W V e : Nat) (layout : W = 4000000+80*T)
    (variance : 3*V ≤ 4*W^3) (small : e ≤ V/4500)
    (xs : List Nat) (greedy : Greedy xs) (fills : 4*budget xs=e) :
    12*T+8*xs.sum ≤ W := by
  cases xs with
  | nil => simp only [List.sum_nil]; omega
  | cons H tail =>
    have first := coin_formula H
    rw [split] at fills
    have limit := (Nat.le_div_iff_mul_le (by decide : 0<4500)).mp small
    have c : 9000*H^3 ≤ W^3 := by omega
    have bound : 20*H ≤ W := by
      by_cases le : 20*H ≤ W
      · exact le
      have strict := Nat.pow_lt_pow_left (show W<20*H by omega) (by decide : 3≠0)
      rw [Nat.mul_pow] at strict
      change W^3 < 8000*H^3 at strict
      omega
    have sum := (bounds H tail greedy).1
    omega

/-- Complete filling result for Calibration.calibrated's divisible energy. -/
theorem pack (T W V e : Nat) (layout : W = 4000000+80*T)
    (variance : 3*V ≤ 4*W^3) (small : e ≤ V/4500) (four : e%4=0) :
    ∃ hs : List Nat, Greedy hs ∧ 4*budget hs=e ∧ 12*T+8*hs.sum ≤ W := by
  obtain ⟨hs,g,b⟩ := exists_greedy (e/4)
  have full : 4*budget hs=e := by rw [b]; omega
  exact ⟨hs,g,full,fits T W V e layout variance small hs g full⟩

/-- Both expanded length and the logarithmic packet count use the same list. -/
theorem pack_with_log (T W V e : Nat) (layout : W = 4000000+80*T)
    (variance : 3*V ≤ 4*W^3) (small : e ≤ V/4500) (four : e%4=0) :
    ∃ hs : List Nat, Greedy hs ∧ 4*budget hs=e ∧ 12*T+8*hs.sum ≤ W ∧
      hs.length ≤ W.log2+21856 := by
  obtain ⟨hs,g,full,width⟩ := pack T W V e layout variance small four
  refine ⟨hs,g,full,width,?_⟩
  cases hs with
  | nil => simp
  | cons H tail =>
    have hp := g.1
    have lim := (bounds H tail g).2
    rw [List.sum_cons] at width
    have log_bound : H.log2 ≤ W.log2 := (Nat.le_log2 (by omega : W≠0)).mpr
      (Nat.le_trans (Nat.log2_self_le (Nat.ne_of_gt hp)) (by omega))
    omega

#print axioms coin_formula
#print axioms exists_greedy
#print axioms halving
#print axioms bounds
#print axioms fits
#print axioms pack
#print axioms pack_with_log
end Packing
