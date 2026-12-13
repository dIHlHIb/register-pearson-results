import Sharp
import GridConverse

/-! State and error frontiers for the sum of 256 unsigned eight-bit inputs. -/
namespace ChipFrontier

theorem rectangle : Register.Optimal 256 255 3968 1793 :=
  ProductBound.rectangle 256 255 3968 32 7 (by decide) (by decide) (by decide) (by decide)

theorem rectangleRadius (D M : Nat) (cap : M ≤ 1793)
    (ok : Register.Feasible 256 255 D M) : 3968 ≤ D := by
  have prod := ProductBound.lowerBound 256 255 D M (by decide) ok
  have hi := Nat.mul_le_mul_left (256+2*D) (show M-1+256 ≤ 2048 by omega)
  omega

theorem shiftWitness :
    DetUpper.Works 256 255 3968 2048 (Shift.encode 256 5) (Shift.decode 256 255 256 5) :=
  Shift.padded 256 255 3968 256 5 2048 (by decide) (by decide) (by decide)

private theorem levels {g q u : Nat} (pos : 0<g) (step : g≤u) (fit : q*u≤255) :
    q ≤ 255/g := (Nat.le_div_iff_mul_le pos).mpr
  (Nat.le_trans (Nat.mul_le_mul_left q step) fit)

/-- With eleven bits, every common shift attaining radius 3968 has exactly
    the same active count and shift, even with an arbitrary decoder. -/
theorem shiftParameters (D a r M : Nat) (ha : a≤256) (hp : 0<M) (cap : M≤2048)
    (radius : D≤3968) (d : Nat → Nat)
    (ok : DetUpper.Works 256 255 D M (Shift.encode a r) d) :
    D=3968 ∧ a=256 ∧ r=5 := by
  have enc : Shift.encode a r = DetUpper.code a (2^r) := by
    funext i x
    simp [Shift.encode,DetUpper.code,Nat.shiftRight_eq_div_pow]
  rw [enc] at ok
  obtain ⟨err,states⟩ := GridConverse.necessary 256 255 D a (2^r) M ha
    (Nat.two_pow_pos _) hp (by omega) d ok
  by_cases low : r≤4
  · have small : 2^r≤16 := Nat.pow_le_pow_right (by decide) low
    have := Nat.mul_le_mul_left a (levels (Nat.two_pow_pos _) small (by decide : 15*16≤255))
    omega
  · have high : 32≤2^r := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 5≤r)
    have := Nat.mul_le_mul_left a (show 31≤2^r-1 by omega)
    have active : a=256 := by omega
    have eqD : D=3968 := by omega
    subst a
    have eqr : r=5 := by
      apply Classical.byContradiction
      intro h
      have next : 64≤2^r := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 6≤r)
      omega
    exact ⟨eqD,rfl,eqr⟩

theorem shiftRadius (D a r M : Nat) (ha : a≤256) (hp : 0<M) (cap : M≤2048)
    (d : Nat → Nat) (ok : DetUpper.Works 256 255 D M (Shift.encode a r) d) :
    3968≤D := by
  by_cases h : D≤3968
  · exact Nat.le_of_eq (shiftParameters D a r M ha hp cap h d ok).1.symm
  · omega

theorem divisionWitness :
    DetUpper.Works 256 255 3698 2048 (DetUpper.code 255 29) (fun y => 29*y+3697) :=
  DetUpper.padded_protocol 256 255 3698 255 29 (by decide) (by decide)
    (by decide) 2048 (by decide)

/-- Integer division gives radius 3698, and its optimal parameter pair is unique. -/
theorem divisionParameters (D a g M : Nat) (ha : a≤256) (hg : 0<g) (hp : 0<M)
    (cap : M≤2048) (radius : D≤3698) (d : Nat → Nat)
    (ok : DetUpper.Works 256 255 D M (DetUpper.code a g) d) :
    D=3698 ∧ a=255 ∧ g=29 := by
  obtain ⟨err,states⟩ := GridConverse.necessary 256 255 D a g M ha hg hp (by omega) d ok
  by_cases low : g≤28
  · have := Nat.mul_le_mul_left a (levels hg low (by decide : 9*28≤255))
    by_cases one : g=1
    · subst g
      simp at states
      omega
    · have cost := Nat.mul_le_mul_left a (show 1≤g-1 by omega)
      omega
  · have base := Nat.mul_le_mul_left a (show 28≤g-1 by omega)
    have someInactive : a≤255 := by
      by_cases mid : g≤31
      · have := Nat.mul_le_mul_left a (levels hg mid (by decide : 8*31≤255))
        omega
      · have := Nat.mul_le_mul_left a (show 31≤g-1 by omega)
        omega
    have active : a=255 := by omega
    subst a
    omega

theorem divisionRadius (D a g M : Nat) (ha : a≤256) (hg : 0<g) (hp : 0<M)
    (cap : M≤2048) (d : Nat → Nat) (ok : DetUpper.Works 256 255 D M (DetUpper.code a g) d) :
    3698≤D := by
  by_cases h : D≤3698
  · exact Nat.le_of_eq (divisionParameters D a g M ha hg hp cap h d ok).1.symm
  · omega

set_option maxRecDepth 8192 in
private theorem supportFive (j : Fin 256) : 66≤5*(255/(j.val+1))+j.val := by decide +revert

theorem states4096 (M : Nat) (ok : Register.Feasible 256 255 4096 M) : 1742≤M := by
  have := Sharp.price 256 255 4096 M 5 1 66 ok (fun j hj => by
    simpa using supportFive ⟨j,by omega⟩)
  omega

set_option maxRecDepth 8192 in
private theorem supportThree (j : Fin 256) : 52≤3*(255/(j.val+1))+j.val := by decide +revert

/-- A second supporting line lower-bounds the optimal error of every
    eleven-bit finite abelian group, with unrestricted position-dependent encoders. -/
theorem groupRadius (D M : Nat) (cap : M≤2048) (ok : Register.Feasible 256 255 D M) :
    3586≤D := by
  have := Sharp.price 256 255 D M 3 1 52 ok (fun j hj => by
    simpa using supportThree ⟨j,by omega⟩)
  omega

/-- Each sender may saturate the same floor quantizer at a different output.
    Clipping at c increases the largest residual to max (g-1) (n-g*c). -/
theorem clippedProtocol (t n g D M : Nat) (c e : Nat → Nat) (gp : 0<g)
    (residual : ∀ i, i<t → g-1≤e i ∧ n≤g*c i+e i)
    (budget : Counting.count t e≤2*D) (size : Counting.count t c<M) :
    DetUpper.Works t n D M (fun i x => min (x/g) (c i)) (fun y => g*y+D) := by
  intro x hx
  let z := fun i => min (x i/g) (c i)
  have fit := Counting.mono t z c (fun i _ => Nat.min_le_right _ _)
  have lo := Counting.mono t (fun i => g*z i) x (fun i _ =>
    Nat.le_trans (Nat.mul_le_mul_left g (Nat.min_le_left _ _)) (Nat.mul_div_le (x i) g))
  have hi := Counting.mono t x (fun i => g*z i+e i) (by
    intro i hi
    obtain ⟨floorError,clipError⟩ := residual i hi
    by_cases small : x i/g≤c i
    · simp only [z,Nat.min_eq_left small]
      have := Nat.div_add_mod (x i) g
      have := Nat.mod_lt (x i) gp
      omega
    · simpa only [z,Nat.min_eq_right (Nat.le_of_not_ge small)] using Nat.le_trans (hx i hi) clipError)
  rw [Counting.scale] at lo
  rw [Counting.add,Counting.scale] at hi
  change Counting.count t x≤g*(Counting.count t z%M)+D+D ∧
    g*(Counting.count t z%M)+D≤Counting.count t x+D
  rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt fit size)]
  omega

set_option maxRecDepth 8192 in
/-- 255 senders use nine levels, one uses eight. The aggregate uses all
    eleven bits and is within ten units of the unrestricted lower bound. -/
theorem clippedEleven :
    DetUpper.Works 256 255 3596 2048
      (fun i x => min (x/29) (if i<255 then 8 else 7)) (fun y => 29*y+3596) := by
  apply clippedProtocol 256 255 29 3596 2048 _ (fun i => if i<255 then 28 else 52)
    (by decide)
  · intro i _
    split <;> decide
  · decide
  · decide

set_option maxRecDepth 8192 in
/-- With radius 4096, eight senders can give up one level each. -/
theorem clipped4096 :
    DetUpper.Works 256 255 4096 1785
      (fun i x => min (x/32) (if i<248 then 7 else 6)) (fun y => 32*y+4096) := by
  apply clippedProtocol 256 255 32 4096 1785 _ (fun i => if i<248 then 31 else 63)
    (by decide)
  · intro i _
    split <;> decide
  · decide
  · decide

#print axioms rectangle
#print axioms rectangleRadius
#print axioms shiftWitness
#print axioms shiftParameters
#print axioms shiftRadius
#print axioms divisionWitness
#print axioms divisionParameters
#print axioms divisionRadius
#print axioms states4096
#print axioms groupRadius
#print axioms clippedProtocol
#print axioms clippedEleven
#print axioms clipped4096
end ChipFrontier
