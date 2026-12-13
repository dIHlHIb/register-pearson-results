import PlateauCore

namespace Slope
open UniqueSum UniqueSum.Group RegisterLower Counting
variable {G : Type} [Group G]

private def fillLevels (c k i : Nat) := min c (k-i*c)

private theorem sumLevels (t c k : Nat) : count t (fillLevels c k)=min k (t*c) := by
  induction t with
  | zero => simp [count]
  | succ t ih =>
    rw [count,ih,Nat.succ_mul]
    unfold fillLevels
    omega

private theorem aggregate (t : Nat) (e : Code G) (d : G) (x z : Inputs)
    (row : ∀ i, i<t → e i (x i)=mul d (z i)+e i 0) :
    msg t e x=mul d (count t z)+msg t e (fun _ => 0) := by
  induction t with
  | zero => exact (zero_add _).symm
  | succ t ih =>
    change e t (x t)+msg t e x=mul d (count t z+z t)+(e t 0+msg t e (fun _ => 0))
    rw [row t (by omega),ih (fun i hi => row i (by omega)),mul_add]
    letI : Std.Associative (fun a b : G => a+b) := ⟨add_assoc⟩
    letI : Std.Commutative (fun a b : G => a+b) := ⟨add_comm⟩
    ac_rfl

/-- Both endpoints of the possible true sums produce the same observation.
    At the exact error budget the only possible decoder is their midpoint. -/
theorem forcedDecoder {N c r t D : Nat} {G : Type} [Group G] {e : Code G}
    {dec : G → Nat} {d : G} (works : Register.Works t N D e dec)
    (rect : (r+1)*(c+1)=N+1) (budget : r*t=2*D)
    (aligned : ∀ i, i<t → Aligned N r d (e i)) :
    ∀ k : Nat, k≤c*t → dec (mul d k+msg t e (fun _ => 0))=(r+1)*k+D := by
  intro k bound
  let z := fillLevels c k
  have amount : count t z=k := by
    rw [show z=fillLevels c k by rfl,sumLevels,Nat.mul_comm t c,Nat.min_eq_left bound]
  have endp : (r+1)*c+r=N := by rw [Nat.mul_succ] at rect; omega
  have realizes (p : Nat) (hp : p≤r) :
      ∃ x : Inputs, Fits t N x ∧ count t x=(r+1)*k+t*p ∧
        msg t e x=mul d k+msg t e (fun _ => 0) := by
    let x := fun i => (r+1)*z i+p
    have fit : Fits t N x := by
      intro i _
      have := Nat.mul_le_mul_left (r+1) (Nat.min_le_left c (k-i*c))
      unfold x z fillLevels
      omega
    refine ⟨x,fit,?_,?_⟩
    · change count t (fun i => (r+1)*z i+(fun _ => p) i)=_
      rw [Counting.add,Counting.scale,Counting.const,amount]
    · rw [←amount]
      apply aggregate
      intro i hi
      have eq := aligned i hi (x i) (fit i hi)
      unfold x at eq
      rwa [Nat.mul_add_div (Nat.zero_lt_succ r),Nat.div_eq_of_lt (by omega : p<r+1),
        Nat.add_zero] at eq
  obtain ⟨low,lowFit,lowSum,lowCode⟩ := realizes 0 (Nat.zero_le _)
  obtain ⟨high,highFit,highSum,highCode⟩ := realizes r (Nat.le_refl _)
  have upper := (works low lowFit).2
  have lower := (works high highFit).1
  rw [lowCode,lowSum,Nat.mul_zero,Nat.add_zero] at upper
  rw [highCode,highSum,Nat.mul_comm t r,budget] at lower
  omega

#print axioms forcedDecoder
end Slope
