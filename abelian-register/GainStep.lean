import Std
namespace RegisterLimit
/- Integer comparison for an arbitrary row, with no monotonicity assumption.
   A/D is the slope and W is a bound on the scaled residual range. -/
def Band (N : Nat) (q : Nat → Int) (D A W : Int) : Prop :=
  ∀ x y : Nat, x ≤ N → y ≤ N →
    (x:Int)*D - q x*A - ((y:Int)*D - q y*A) ≤ W

variable {N h k : Nat} {q : Nat → Int} {D A W : Int}

theorem gapStep (r : Band N q D A W) (hd : 0 < D)
    (ha : (h:Int)*D ≤ A) (hw : W < (h:Int)*D)
    (x : Nat) (hx : x+h ≤ N) : q (x+h) = q x+1 := by
  have a := r (x+h) x hx (by omega)
  have b := r x (x+h) (by omega) hx
  simp only [Int.natCast_add, Int.add_mul] at a b
  have hp := Int.mul_nonneg (show (0:Int) ≤ h by omega) (Int.le_of_lt hd)
  by_cases j : q (x+h) ≤ q x
  · have := Int.mul_le_mul_of_nonneg_right j (show 0 ≤ A by omega)
    omega
  by_cases j' : q x+2 ≤ q (x+h)
  · have e := Int.mul_le_mul_of_nonneg_right j' (show 0 ≤ A by omega)
    rw [Int.add_mul] at e
    omega
  omega

theorem gapRepeat (r : Band N q D A W) (hd : 0 < D)
    (ha : (h:Int)*D ≤ A) (hw : W < (h:Int)*D)
    (x j : Nat) (hx : x+j*h ≤ N) : q (x+j*h) = q x+j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc] at hx ⊢
    rw [gapStep r hd ha hw _ hx, ih (by omega)]
    omega

theorem rise {n : Nat} (hn : q 0 < q n) : ∃ i, i<n ∧ q i<q (i+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases u : q n < q (n+1)
    · exact ⟨n,by omega,u⟩
    obtain ⟨i,hi,j⟩ := ih (by omega)
    exact ⟨i,by omega,j⟩

theorem narrowBand (r : Band N q D A W) (hd : 0 < D)
    (ha : (h:Int)*D ≤ A) (hw : W < (h:Int)*D)
    (hk : 1 ≤ k) (hn : k*h ≤ N) :
    (k:Int) ≤ q N-q 0 ∧
      (h:Int)*D-D + (k:Int)*(A-(h:Int)*D) ≤ W := by
  have bnd := Nat.mul_le_mul_right h hk
  rw [Nat.one_mul] at bnd
  have t := gapStep r hd ha hw 0 (by omega)
  rw [Nat.zero_add] at t
  have hp := Int.mul_nonneg (show (0:Int) ≤ h by omega) (Int.le_of_lt hd)
  constructor
  · have t' := gapRepeat r hd ha hw 0 k (by omega)
    rw [Nat.zero_add] at t'
    by_cases e : q N < q (k*h)
    · have a := r N (k*h) (by omega) hn
      have b := Int.mul_le_mul_of_nonneg_right (show q N+1 ≤ q (k*h) by omega)
        (show 0≤A by omega)
      rw [Int.add_mul,Int.one_mul] at b
      have := Int.mul_le_mul_of_nonneg_right (show ((k*h : Nat):Int) ≤ (N:Int) by omega)
        (Int.le_of_lt hd)
      omega
    omega
  obtain ⟨x,hx,he⟩ := rise (show q 0<q h by omega)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k≠0 by omega)
  rw [Nat.succ_mul] at hn
  have fit : x+1+j*h≤N := by omega
  have a := r x (x+1+j*h) (by omega) fit
  rw [gapRepeat r hd ha hw _ j fit] at a
  have b := Int.mul_le_mul_of_nonneg_right (show q x+1 ≤ q (x+1) by omega)
    (show 0≤A by omega)
  simp only [Int.natCast_add,Int.natCast_succ,Int.natCast_mul,Int.natCast_one,
    Int.add_mul,Int.one_mul,Int.mul_assoc,Int.mul_sub] at a b ⊢
  omega
#print axioms narrowBand
end RegisterLimit
