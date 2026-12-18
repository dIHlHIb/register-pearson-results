import ScaleBox
namespace TripleSearch.Frame
open BlockError Coherent CorrelationKernel
open Ledger MarginRaw PatternBound Trace
open Universal


variable {h m : Nat} {R C d : Int} {w y : Seq}

def payload (w y : Seq) (m h : Nat) : Int :=
  if h≤m then Universal.inner (residual w h) y m else -Universal.inner (box w h) y m

def Factor (m h : Nat) (d : Int) :=
  if h≤m then d*d*h≤(m:Int) else d*d*m≤(h:Int)

theorem mainPrice (p : Prefixes w h R) (a : Aff y m) (pos : 0≤R) (mp : 0<m)
    (q : R*R≤(h:Int)*(C*C)) (fit : Factor m h d) :
    (d*payload w y m h)*(d*payload w y m h)≤
      (h:Int)*h*(192*(C*C)*Universal.energy y m) := by
  have c := RampEnergy.sqn C
  have b := RampEnergy.sqn d
  have e : 0≤Universal.energy y m := energyPos _ _
  have t := Int.mul_nonneg (show (0:Int)≤h by omega) c
  have v : 0≤(h:Int)*h*(192*(C*C)*Universal.energy y m) :=
    Int.mul_nonneg (RampEnergy.sqn _) (Int.mul_nonneg (Int.mul_nonneg (by decide) c) e)
  unfold payload
  unfold Factor at fit
  split
  · rename_i l
    rw [if_pos l] at fit
    apply Int.le_of_mul_le_mul_left _ (show (0:Int)<m by omega)
    have r := residualPrice p a pos
    have s : 0≤192*(h:Int)*h*Universal.energy y m :=
      Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by decide) (by omega)) (by omega)) e
    have j := Int.mul_le_mul_of_nonneg_left q s
    have f := Int.mul_le_mul_of_nonneg_right fit v
    have g := Int.mul_le_mul_of_nonneg_left r b
    apply Int.le_trans _ f
    apply Int.le_trans (b:=d*d*(192*(h:Int)*h*(R*R)*Universal.energy y m))
    · apply regroup g <;> ac_rfl
    apply regroup (Int.mul_le_mul_of_nonneg_left j b) <;> ac_rfl
  · rename_i l
    rw [if_neg l] at fit
    have g := Int.mul_le_mul_of_nonneg_left (boxPrice p y m) b
    rw [Int.mul_neg,Int.neg_mul_neg]
    have z := Int.mul_le_mul fit q (RampEnergy.sqn _) (by omega)
    have r := Int.mul_le_mul_of_nonneg_right z e
    have u : 0≤(h:Int)*h*(C*C)*Universal.energy y m :=
      Int.mul_nonneg (Int.mul_nonneg (RampEnergy.sqn _) c) e
    apply Int.le_trans (b:=(h:Int)*h*(C*C)*Universal.energy y m)
    · apply Int.le_trans (b:=d*d*((m:Int)*(R*R)*Universal.energy y m))
      · apply regroup g <;> ac_rfl
      apply regroup r <;> ac_rfl
    rw [show (h:Int)*h*(192*(C*C)*Universal.energy y m)=
      192*((h:Int)*h*(C*C)*Universal.energy y m) by ac_rfl]
    omega


#print axioms mainPrice
end TripleSearch.Frame
