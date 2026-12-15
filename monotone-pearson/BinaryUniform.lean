import BinaryAlternation
namespace BinaryPearson
open Coherent CorrelationKernel MarginRaw BlockError Carrier PieceSigns PatternBound PatternBound.Bounded
variable {r s W g J a m q i j n k P L d T b : Nat} {U A B : Int} {x y : Seq}

variable {L E D Z G p c : Int}

theorem byEdges (x y : Seq) (hi : i<n)
    (bound : total (n+W-1) (sq (forward x))≤E) :
    sq (forward (prodAt W x y)) i ≤ E*((W:Int)*cov W y y) := by
  have h := dotCost (center W y) (shift (forward x) i) W
  dsimp only [shift] at h
  rw [PatternBound.dot,centeredMass] at h
  have f := Int.le_trans (portion (i:=i) (n:=W) (W:=n+W-1)
    (forward x) (by omega)) bound
  have z : 0≤(W:Int)*cov W y y := by rw [←centeredMass]; exact energyPos _ _
  rw [deriv,sq,Int.mul_comm E]
  exact Int.le_trans h (Int.mul_le_mul_of_nonneg_left f z)

theorem byChanges (x y : Seq) (hi : i<n)
    (range : ∀ j, j<n+W → mag (x j)≤D) :
    sq (forward (prodAt W x y)) i ≤ D*D*(tv W y*tv W y) := by
  have e : mag (forward (prodAt W x y) i) ≤ D*tv W y := by
    rw [forward,←difference]
    apply Int.le_trans (magSum _ _)
    unfold Bounded.mass tv
    rw [←left]
    apply mono
    intro j hj
    dsimp only
    rw [magMul,Int.mul_comm]
    exact Int.mul_le_mul_of_nonneg_right (range _ (by omega)) (nn _)
  have u := Int.mul_self_le_mul_self (nn _) e
  have a (v : Int) : mag v*mag v=v*v := by unfold mag; split <;> first | exact Int.neg_mul_neg _ _ | rfl
  rw [a,show D*tv W y*(D*tv W y)=D*D*(tv W y*tv W y) by ac_rfl] at u
  exact u

/-- A sufficient test using actual maximum variance change Z, minimum
    variance L, squared jump energy E and text amplitude D. -/
theorem uniformDecision (x y : Seq) (f : Nat → Bool)
    (gp : 0<G) (pp : 0≤p) (cp : 0<c) (pc : p≤c) (lp : 0<L) (yp : 0<cov W y y)
    (low : ∀ i, i≤n → L≤varAt W x i)
    (slope : ∀ i, i<n → mag (varAt W x i-varAt W x (i+1))≤Z)
    (range : ∀ j, j<n+W → mag (x j)≤D)
    (bound : total (n+W-1) (sq (forward x))≤E)
    (gap : ∀ i, i≤n → Margin G p c (energy x y W i) (prodAt W x y i) (f i))
    (safe : G*Z<L)
    (small : G*G*(E*((W:Int)*cov W y y))<L*cov W y y ∨
      G*G*(D*D*(tv W y*tv W y))<L*cov W y y) :
    ∀ j, j≤n → f j=f 0 := by
  have edge (i : Nat) (hi : i<n) : f (i+1)=f i := by
    have h := low i (by omega)
    have k := low (i+1) (by omega)
    have a := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt yp)
    have b := Int.mul_le_mul_of_nonneg_right k (Int.le_of_lt yp)
    have u := gap i (by omega)
    have v := gap (i+1) (by omega)
    have s := slope i hi
    change Margin G p c (varAt W x i*cov W y y) _ _ at u
    change Margin G p c (varAt W x (i+1)*cov W y y) _ _ at v
    have m := Int.mul_pos lp yp
    have e : G*G*sq (forward (prodAt W x y)) i<L*cov W y y := by
      rcases small with l|r
      · exact Int.lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_left (byEdges x y hi bound)
          (RampEnergy.sqn G)) l
      exact Int.lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_left (byChanges x y hi range)
        (RampEnergy.sqn G)) r
    change G*G*((prodAt W x y (i+1)-prodAt W x y i)*(prodAt W x y (i+1)-prodAt W x y i))<_ at e
    have tilt (d t : Int) (w : d-t≤Z) : G*(d*cov W y y-t*cov W y y)<L*cov W y y := by
      rw [←Int.sub_mul,←Int.mul_assoc]
      exact Int.mul_lt_mul_of_pos_right (Int.lt_of_le_of_lt
        (Int.mul_le_mul_of_nonneg_left w (Int.le_of_lt gp)) safe) yp
    have j := tilt (varAt W x i) (varAt W x (i+1)) (by unfold mag at s; split at s <;> omega)
    have l := tilt (varAt W x (i+1)) (varAt W x i) (by unfold mag at s; split at s <;> omega)
    cases z : f i <;> cases t : f (i+1) <;> try rfl
    · rw [z] at u; rw [t] at v
      have d := change gp pp cp pc (by omega) (by omega) v u
      rw [show (prodAt W x y i-prodAt W x y (i+1))*(prodAt W x y i-prodAt W x y (i+1))=
        (prodAt W x y (i+1)-prodAt W x y i)*(prodAt W x y (i+1)-prodAt W x y i) by
          rw [show prodAt W x y i-prodAt W x y (i+1)= -(prodAt W x y (i+1)-prodAt W x y i) by omega,
            Int.neg_mul_neg]] at d
      omega
    rw [z] at u; rw [t] at v
    have d := change gp pp cp pc (by omega) (by omega) u v
    omega
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih => exact (edge _ (by omega)).trans (ih (by omega))

#print axioms byEdges
#print axioms byChanges
#print axioms uniformDecision
end BinaryPearson
