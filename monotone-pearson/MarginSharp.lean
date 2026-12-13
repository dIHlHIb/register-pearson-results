import MarginUpper
import MarginScale
import MarginTransfer
import MarginFamily

namespace MarginRaw
open Placed Combined Quadratic MarginRows BlockError CorrelationKernel

theorem actualTest (x y : Seq) (W : Nat) (p q : Int) (i : Nat) :
    accepted x y W p q i=true ↔ PearsonGate.passes p q (cov W (shift x i) (shift x i))
      (cov W y y) (cov W (shift x i) y) := by
  unfold accepted MarginGap.test energy PearsonGate.passes
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  generalize cov W (shift x i) (shift x i) = a
  generalize cov W y y = b
  generalize cov W (shift x i) y = c
  rw [show q*q*(6*c)*(6*c) = 36*(q*q*(c*c)) by change _=(6*6:Int)*_; ac_rfl,
      show 36*p*p*(a*b)=36*(p*p*(a*b)) by ac_rfl]
  omega

theorem atZero (X Y : Int → Int) (W k : Nat) :
    accepted (fun i => X i) (fun i => Y i) W 9999 10000 k=true ↔
      Buffered.perturbedTest W k X Y 0 := by
  rw [actualTest]
  unfold Buffered.perturbedTest Buffered.rawTest shift
  simp only [MarginEnergy.covEq,Int.zero_mul,Int.add_zero,shift,Int.natCast_add]

theorem examples (m : Nat) (mp : 0<m) :
    ∃ (x y : Seq) (r s : Nat),
      Instance x y (width m 10) (span m 10) r s (25*(width m 10)^3) 9999 10000 ∧
      r+s≤1000000*m ∧
      m*m≤outputs x y (width m 10) (span m 10) 9999 10000 := by
  obtain ⟨hs,bound,rule,_⟩ := MarginFamily.family m mp
  let A := expand false (zeroRows m)
  let B := expand true (zeroRows m)
  let X := text A
  let Y := pattern B hs
  let x := fun i : Nat => X i
  let y := fun i : Nat => Y i
  let W := width m 10
  let n := span m 10
  have wide : 2≤W := by unfold W width; omega
  have short : n≤W := by unfold W width n span; omega
  have sx : Steps x (n+W) := by
    intro i _
    simpa only [x,X,Int.natCast_succ] using textSlope A mp i
  have sy : Steps y W := by
    intro i _
    simpa only [y,Y,Int.natCast_succ] using patternSlope B hs mp i
  have gap : separated x y W n (25*W^3) 9999 10000 := by
    intro k top
    have stable := (rule k top (-1) (by decide) (by decide)).trans
      (rule k top 1 (by decide) (by decide)).symm
    have eq : (fun j : Nat => X ((k:Int)+j))=shift x k := by
      funext j
      simp only [shift,x,Int.natCast_add]
    have step : Steps (fun j : Nat => X ((k:Int)+j)) W := eq.symm ▸ shiftSteps sx top
    have g := MarginEnergy.transfer W k X Y wide step sy stable
    rw [eq] at g
    exact g
  obtain ⟨tx,ty⟩ := sparseSignals A B hs
  refine ⟨x,y,m*(26*(10+1)),m*(26*(10+1))+26*hs.length+26,
    ⟨wide,short,by omega,Nat.mul_pos (by decide) (Nat.pow_pos (by omega)),by decide,
     sx,sy,MarginScale.cover tx,MarginScale.cover ty,gap⟩,MarginScale.budget mp bound,?_⟩
  apply MarginScale.many mp
  intro i hi
  exact (atZero X Y W i).trans (rule i hi 0 (by decide) (by decide))

/-- For the very same class and the very same count used in upper,
    a smaller rational exponent fails even at the fixed threshold 0.9999. -/
theorem sharp (a b C : Nat) (below : 6*a<b) :
    ∃ (x y : Seq) (W n r s G : Nat), Instance x y W n r s G 9999 10000 ∧
      (C*(r+s))^b*G^a < (outputs x y W n 9999 10000)^b := by
  obtain ⟨m,mp,large⟩ := MarginScale.witness a b C below
  obtain ⟨x,y,r,s,inst,budget,count⟩ := examples m mp
  refine ⟨x,y,_,_,r,s,_,inst,?_⟩
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left C budget) b))
    (Nat.lt_of_lt_of_le large (Nat.pow_le_pow_left count b))

#print axioms actualTest
#print axioms examples
#print axioms sharp
end MarginRaw
