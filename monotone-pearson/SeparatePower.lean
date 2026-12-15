import SeparateChoice
namespace Separate
open Coherent CorrelationKernel MarginRaw BlockError Pulses
variable {r s W H G S a b h g m q : Nat}


theorem Choice.power (w : Choice r s W H G S h g a b m q) (i : Nat) (hi : i<a)
    (out : b≠a) : 24*sq (A b) i≤(4:Int)^(H-1) := by
  have bp := Nat.lt_of_lt_of_le w.tests w.small
  have u := w.fit
  have e := w.spread
  have le := w.levels
  have t : h+3≤H := by
    rcases le with z|z
    · rw [z,Nat.one_mul] at e
      omega
    exact z
  have j := (Nat.div_lt_iff_lt_mul bp).mpr (Nat.lt_of_lt_of_le hi e)
  have p (v : Nat) : (2:Int)^v*2^v=4^v := by
    induction v with
    | zero => decide
    | succ v ih =>
      rw [Int.pow_succ,Int.pow_succ,←ih]
      rw [show (4:Int)=2*2 by decide]
      ac_rfl
  unfold sq A
  rw [p]
  have mono (x y : Nat) (le : x≤y) : (4:Int)^x≤4^y := by
    induction y with
    | zero => rw [show x=0 by omega]; exact Int.le_refl _
    | succ y ih =>
      by_cases z : x=y+1
      · rw [z]; exact Int.le_refl _
      have := ih (by omega)
      have := Int.pow_pos (by decide : (0:Int)<4) (m:=y)
      rw [Int.pow_succ,Int.mul_comm _ 4]; omega
  have lim := mono (i/b+3) (H-1) (by omega)
  have := Int.pow_pos (by decide : (0:Int)<4) (m:=i/b)
  rw [Int.pow_succ,Int.pow_succ,Int.pow_succ] at lim
  simp only [Int.mul_comm _ (4:Int)] at lim
  omega

theorem powerAtLeast (b j : Nat) : 1≤sq (A b) j := by
  have u := (growth (j/b)).1
  exact Int.mul_le_mul (show (1:Int)≤A b j from u) (show (1:Int)≤A b j from u)
    (by decide) (Int.le_of_lt u)

theorem Choice.ratio (w : Choice r s W H G S h g a b m q) (i j : Nat)
    (hi : i<a) (u v : Int) (np : 0≤v)
    (early : b=a → u=v)
    (ub : u≤3*((W:Int)*(b*sq (A b) i)))
    (lb : (W:Int)*(b*sq (A b) j)≤8*v) : u≤4^(H-1)*v := by
  have pow : 0<(4:Int)^(H-1) := Int.pow_pos (by decide)
  by_cases eq : b=a
  · have h := Int.mul_le_mul_of_nonneg_right (show (1:Int)≤4^(H-1) from pow) np
    rw [Int.one_mul] at h
    rwa [early eq]
  have bp : 0≤(W:Int)*b := Int.mul_nonneg (by omega) (by omega)
  have lo := Int.mul_le_mul_of_nonneg_left (powerAtLeast b j) bp
  rw [Int.mul_one,Int.mul_assoc] at lo
  have up := Int.mul_le_mul_of_nonneg_left (w.power i hi eq) bp
  rw [Int.mul_left_comm _ 24,Int.mul_assoc (W:Int),Int.mul_comm _ ((4:Int)^(H-1))] at up
  have z := Int.mul_le_mul_of_nonneg_left (Int.le_trans lo lb) (Int.le_of_lt pow)
  rw [Int.mul_left_comm _ 8] at z
  omega

#print axioms Choice.ratio

end Separate
