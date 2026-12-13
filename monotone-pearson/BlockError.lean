import Std

/-! Exact integer bounds for a uniformly sampled block. The covariance
numerator is n times the centered sum of products. -/
namespace BlockError

def total : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n+1, f => total n f + f n

def cov (n : Nat) (x y : Nat → Int) : Int :=
  (n:Int)*total n (fun i => x i*y i) - total n x * total n y

def weight (n : Nat) : Int := (n:Int)^3-(n:Int)

def gentle (n : Nat) (x : Nat → Int) : Prop :=
  ∀ i, i+1<n → (x (i+1)-x i).natAbs≤1

def steep (n : Nat) (x : Nat → Int) : Prop :=
  ∀ i, i+1<n → 3≤x (i+1)-x i

private theorem tsumSub (n : Nat) (f g : Nat → Int) :
    total n (fun i => f i-g i)=total n f-total n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total,ih]; omega

private theorem tsumMul (n : Nat) (f : Nat → Int) (c : Int) :
    total n (fun i => c*f i)=c*total n f := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp only [total,ih,Int.mul_add]

private theorem tsumMulR (n : Nat) (f : Nat → Int) (c : Int) :
    total n (fun i => f i*c)=total n f*c := by
  simpa only [Int.mul_comm c] using tsumMul n f c

private theorem tsumConst (n : Nat) (c : Int) : total n (fun _ => c)=(n:Int)*c := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp [total,ih,Int.add_mul]

private theorem tsumNeg (n : Nat) (f : Nat → Int) :
    total n (fun i => -f i) = -(total n f) := by
  simpa using tsumMul n f (-1)

private theorem tsumLe {n : Nat} {f g : Nat → Int} (le : ∀ i, i<n → f i≤g i) :
    total n f≤total n g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    have := ih fun i hi => le i (by omega)
    have := le n (by omega)
    simp only [total]
    omega

private def pair (x y : Nat → Int) (i j : Nat) := (x j-x i)*(y j-y i)
private def pairs (n : Nat) (f : Nat → Nat → Int) :=
  total n (fun j => total n (fun i => f i j))

private theorem pairIdentity (n : Nat) (x y : Nat → Int) :
    pairs n (pair x y) = 2*cov n x y := by
  unfold pairs pair cov
  simp only [Int.sub_mul,Int.mul_sub,tsumSub,tsumConst,tsumMul,tsumMulR]
  simp only [Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]
  simp only [← Int.mul_assoc]
  rw [show (n:Int)*2*total n (fun i => x i*y i) = 2*((n:Int)*total n (fun i => x i*y i)) by ac_rfl]
  omega

private theorem pairsLe {n : Nat} {f g : Nat → Nat → Int}
    (le : ∀ i j, i<n → j<n → f i j≤g i j) : pairs n f≤pairs n g :=
  tsumLe (fun j hj => tsumLe (fun i hi => le i j hi hj))

private def ramp (i : Nat) : Int := i

private theorem rampSums (n : Nat) :
    2*total n ramp = (n:Int)*((n:Int)-1) ∧
    6*total n (fun i => ramp i*ramp i) = (n:Int)*((n:Int)-1)*(2*(n:Int)-1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨one,two⟩ := ih
    simp only [total,ramp,Int.natCast_succ,Int.add_mul,Int.mul_add,Int.sub_mul,
      Int.mul_sub,Int.one_mul,Int.mul_one,Int.mul_assoc] at one two ⊢
    simp only [Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] at one two ⊢
    simp only [← Int.mul_assoc] at one two ⊢
    omega

theorem rampExact (n : Nat) : 12*cov n ramp ramp=(n:Int)*weight n := by
  obtain ⟨one,two⟩ := rampSums n
  let s := total n ramp
  let q := total n (fun i => ramp i*ramp i)
  change 2*s = _ at one
  change 6*q = _ at two
  change 12*((n:Int)*q-s*s)=(n:Int)*weight n
  calc
    _ = 2*((n:Int)*(6*q)) - 3*((2*s)*(2*s)) := by
      rw [Int.mul_sub]
      congr 1
      · change (2*6:Int)*_ = _
        ac_rfl
      · change (3*(2*2):Int)*_ = _
        ac_rfl
    _ = _ := by
      rw [one,two]
      simp only [weight,Int.pow_succ,Int.pow_zero,Int.one_mul,Int.sub_mul,Int.mul_sub,Int.mul_one]
      simp only [Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]
      simp only [← Int.mul_assoc]
      omega

private theorem gentleGap {n : Nat} {x : Nat → Int} (h : gentle n x)
    {i j : Nat} (ij : i≤j) (last : j<n) : (x j-x i).natAbs≤j-i := by
  induction j with
  | zero =>
    have : i=0 := by omega
    subst i
    simp
  | succ j ih =>
    by_cases eq : i=j+1
    · subst i; simp
    · have := ih (by omega) (by omega)
      have := h j last
      omega

private theorem steepGap {n : Nat} {x : Nat → Int} (h : steep n x)
    {i j : Nat} (ij : i≤j) (last : j<n) : 3*((j:Int)-(i:Int))≤x j-x i := by
  induction j with
  | zero =>
    have : i=0 := by omega
    subst i
    simp
  | succ j ih =>
    by_cases eq : i=j+1
    · subst i; simp
    · have := ih (by omega) (by omega)
      have := h j last
      omega

private theorem gentleAbs {n : Nat} {x : Nat → Int} (h : gentle n x)
    {i j : Nat} (hi : i<n) (hj : j<n) :
    (x j-x i).natAbs≤(ramp j-ramp i).natAbs := by
  unfold ramp
  by_cases ij : i≤j
  · have := gentleGap h ij hj; omega
  · have := gentleGap h (show j≤i by omega) hi; omega

private theorem sqNonneg (a : Int) : 0≤a*a := by
  by_cases pos : 0≤a
  · exact Int.mul_nonneg pos pos
  · have p : 0≤-a := by omega
    simpa only [Int.neg_mul,Int.mul_neg,Int.neg_neg] using Int.mul_nonneg p p

/-- After subtracting the slope-four baseline, unit-step residual signals
can lose at most (n³−n)/12 in the unscaled centered sum of products. -/
theorem residualBound (n : Nat) (x y : Nat → Int) (hx : gentle n x) (hy : gentle n y) :
    12*((cov n x y).natAbs:Int) ≤ (n:Int)*weight n := by
  have point (i j : Nat) (hi : i<n) (hj : j<n) :
      -(pair ramp ramp i j) ≤ pair x y i j ∧ pair x y i j ≤ pair ramp ramp i j := by
    have h := Nat.mul_le_mul (gentleAbs hx hi hj) (gentleAbs hy hi hj)
    rw [← Int.natAbs_mul,← Int.natAbs_mul] at h
    have := sqNonneg (ramp j-ramp i)
    unfold pair
    omega
  have lo := pairsLe (n:=n) (f:=fun i j => -(pair ramp ramp i j)) (g:=pair x y)
    (fun i j hi hj => (point i j hi hj).1)
  have hi := pairsLe (n:=n) (f:=pair x y) (g:=pair ramp ramp)
    (fun i j h₁ h₂ => (point i j h₁ h₂).2)
  have negPairs : pairs n (fun i j => -(pair ramp ramp i j))= -(pairs n (pair ramp ramp)) := by
    simp only [pairs,tsumNeg]
  rw [negPairs,pairIdentity,pairIdentity] at lo
  rw [pairIdentity,pairIdentity] at hi
  rw [← rampExact]
  omega

/-- A block of samples increasing by at least three at each step has at
least nine times the variance of the unit ramp. -/
theorem steepVariance (n : Nat) (x : Nat → Int) (hx : steep n x) :
    9*((n:Int)*weight n) ≤ 12*cov n x x := by
  have ordered (i j : Nat) (ij : i≤j) (hj : j<n) :
      9*pair ramp ramp i j≤pair x x i j := by
    have gap := steepGap hx ij hj
    let t := (j:Int)-(i:Int)
    have gt : 0≤3*t := by dsimp [t]; omega
    have gx : 0≤x j-x i := by dsimp [t] at gt; omega
    have h₁ := Int.mul_le_mul_of_nonneg_left gap gt
    have h₂ := Int.mul_le_mul_of_nonneg_right gap gx
    change 9*(t*t) ≤ (x j-x i)*(x j-x i)
    rw [show 9*(t*t)=(3*t)*(3*t) by change (3*3:Int)*_ = _; ac_rfl]
    exact Int.le_trans h₁ h₂
  have swap (f : Nat → Int) (i j : Nat) : pair f f i j=pair f f j i := by
    unfold pair
    rw [show f j-f i= -(f i-f j) by omega,Int.neg_mul,Int.mul_neg,Int.neg_neg]
  have le := pairsLe (n:=n) (f:=fun i j => 9*pair ramp ramp i j) (g:=pair x x) (by
    intro i j hi hj
    by_cases ij : i≤j
    · exact ordered i j ij hj
    · change 9*pair ramp ramp i j≤pair x x i j
      rw [swap ramp i j,swap x i j]
      exact ordered j i (by omega) hi)
  have scaled : pairs n (fun i j => 9*pair ramp ramp i j)=9*pairs n (pair ramp ramp) := by
    simp only [pairs,tsumMul]
  rw [scaled,pairIdentity,pairIdentity] at le
  rw [← rampExact]
  omega

#print axioms residualBound
#print axioms steepVariance
end BlockError
