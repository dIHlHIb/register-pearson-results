import MarginEnergy
import MarginBuffer
import BufferedGate

/-! Connect the all-shift perturbation test to the integer-scaled margin
    of the very same sample vectors used for the output upper bound. -/
namespace MarginEnergy
open MarginRows Combined BlockError

private theorem sumEnd (l : List Int) (a : Int) : (l++[a]).sum=l.sum+a := by
  induction l with
  | nil => simp
  | cons i l ih => simp [ih,Int.add_assoc]

theorem totalEq (W : Nat) (x : Int → Int) :
    PearsonGate.total (samples W) x=total W (fun j : Nat => x j) := by
  induction W with
  | zero => rfl
  | succ W ih =>
    rw [total,←ih]
    simp [PearsonGate.total,samples,List.range_succ,sumEnd]

theorem covEq (W : Nat) (x y : Int → Int) :
    PearsonGate.cov (samples W) x y=cov W (fun j : Nat => x j) (fun j : Nat => y j) := by
  simp only [PearsonGate.cov,cov,samples_length,totalEq]

theorem varianceBound {x : CorrelationKernel.Seq} {W G : Nat}
    (st : Steps x W) (large : 3*W^3≤G) : cov W x x≤(G:Int)*(W:Int) := by
  have b := sharpUpper st
  have le : (W:Int)*weight W ≤ (W:Int)^3*(W:Int) := by
    rw [weight,Int.mul_comm _ (W:Int)]
    exact Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have n := Nat.mul_le_mul_right W large
  have t : (0:Int)≤(W:Int)^3*(W:Int) := by
    rw [←Int.natCast_pow,←Int.natCast_mul]; omega
  have up := Int.ofNat_le.mpr n
  simp only [Int.natCast_mul,Int.natCast_pow,Int.cast_ofNat_Int,Int.mul_assoc] at up
  omega

theorem transferAt (W i G : Nat) (x y : Int → Int) (wp : 2≤W) (large : 3*W^3≤G)
    (sx : Steps (fun j : Nat => x ((i:Int)+j)) W) (sy : Steps (fun j : Nat => y j) W)
    (stable : Buffered.perturbedTest W i x y (-1) ↔ Buffered.perturbedTest W i x y 1) :
    let X := fun j : Nat => x ((i:Int)+j)
    let Y := fun j : Nat => y j
    MarginGap.Gap (G:Int) 9999 10000 (cov W X X*cov W Y Y) (6*cov W X Y) := by
  intro X Y
  have xPos := (upper wp sx).1
  have yPos := (upper wp sy).1
  have q := Int.mul_pos xPos yPos
  have xLe := varianceBound sx large
  have yLe := varianceBound sy large
  have h := Nat.le_pow (a:=W) (by decide : 0<3)
  have side : 10000≤(G:Int)*9999 := by omega
  apply MarginBuffer.fromPerturb (w:=(W:Int)) (by omega) (by decide) (by decide)
    (by omega) side q (Int.mul_le_mul xLe yLe (by omega) (by omega))
  simp only [Buffered.perturbedTest,Buffered.rawTest,covEq,Int.neg_mul,Int.one_mul,
    PearsonGate.passes,Int.mul_one,Int.sub_eq_add_neg] at stable ⊢
  exact stable

theorem transfer (W i : Nat) (x y : Int → Int) (wp : 2≤W)
    (sx : Steps (fun j : Nat => x ((i:Int)+j)) W) (sy : Steps (fun j : Nat => y j) W)
    (stable : Buffered.perturbedTest W i x y (-1) ↔ Buffered.perturbedTest W i x y 1) :
    let X := fun j : Nat => x ((i:Int)+j)
    let Y := fun j : Nat => y j
    MarginGap.Gap ((25*W^3:Nat):Int) 9999 10000 (cov W X X*cov W Y Y) (6*cov W X Y) :=
  transferAt W i _ x y wp (by omega) sx sy stable

theorem transferTight (W i : Nat) (x y : Int → Int) (wp : 2≤W)
    (sx : Steps (fun j : Nat => x ((i:Int)+j)) W) (sy : Steps (fun j : Nat => y j) W)
    (stable : Buffered.perturbedTest W i x y (-1) ↔ Buffered.perturbedTest W i x y 1) :
    let X := fun j : Nat => x ((i:Int)+j)
    let Y := fun j : Nat => y j
    MarginGap.Gap ((3*W^3:Nat):Int) 9999 10000 (cov W X X*cov W Y Y) (6*cov W X Y) :=
  transferAt W i _ x y wp (Nat.le_refl _) sx sy stable

#print axioms covEq
#print axioms transferAt
#print axioms transfer
#print axioms transferTight
end MarginEnergy
