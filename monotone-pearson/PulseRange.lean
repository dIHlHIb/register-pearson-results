import PulseFamily
import RampEnergy
namespace Pulses
open BlockError CorrelationKernel MarginRaw

def lead (n : Nat) : Seq := fun j => if j=0 then (n:Int) else 1

theorem leadSums (n k : Nat) :
    total (k+1) (lead n)=(n:Int)+k ∧
    total (k+1) (fun i => lead n i*lead n i)=(n:Int)*n+k := by
  induction k with
  | zero => simp [total,lead]
  | succ k ih =>
    rw [total.eq_2 _ (k+1),total.eq_2 _ (k+1),ih.1,ih.2,
      show lead n (k+1)=1 by simp [lead]]
    simp only [Int.mul_one,Int.natCast_succ]; omega

theorem leadEnergy {n m W j : Nat} (pos : 2≤n) (sq : m=n*n)
    (size : W=m*(2*m)) (lt : j<m) :
    let E := (W:Int)*total (j+1) (fun i => lead n i*lead n i) -
      total (j+1) (lead n)*total (j+1) (lead n)
    (W:Int)*m≤2*E ∧ E≤(W:Int)*(2*m) := by
  dsimp only
  obtain ⟨a,b⟩ := leadSums n j
  have sm : (m:Int)=(n:Int)*n := by rw [sq,Int.natCast_mul]
  rw [a,b,←sm]
  have mm : 4≤m := by rw [sq]; exact Nat.mul_le_mul pos pos
  have nm : n≤m := by rw [sq]; exact Nat.le_mul_of_pos_right n (by omega)
  have bound : (n:Int)+j≤(m:Int)+m := by omega
  have loss := Int.mul_le_mul bound bound (by omega) (by omega)
  have smw : (W:Int)=(m:Int)*m+(m:Int)*m := by
    rw [size,show 2*m=m+m by omega,Int.natCast_mul,Int.natCast_add,Int.mul_add]
  have w : 0≤(W:Int) := by omega
  have low := Int.mul_le_mul_of_nonneg_left (show (m:Int)≤m+(j:Int) by omega) w
  have high := Int.mul_le_mul_of_nonneg_left (show (m:Int)+j≤2*m by omega) w
  have c := Int.mul_le_mul_of_nonneg_left (show (4:Int)≤m by omega) w
  have nn := RampEnergy.sqn ((n:Int)+j)
  rw [show ((m:Int)+m)*(m+m)=m*(m:Int)+m*(m:Int)+(m*(m:Int)+m*(m:Int)) by
    simp only [Int.add_mul,Int.mul_add]] at loss
  rw [Int.mul_comm _ 4] at c
  omega

/-- A constant norm ratio with no guard interval. The lead pulse has height n,
    m=n². The ratio of squared centered window norms is at most four. -/
theorem fixedRange {n m W : Nat} (pos : 2≤n) (sq : m=n*n)
    (size : W=m*(2*m)) :
    Family m (train W (2*m) (lead n)) (wave W (2*m)) ((2*(m:Int))*(2*m)) ∧
    ∀ i, i<W →
      let x := shift (train W (2*m) (lead n)) i
      (W:Int)*m≤2*cov W x x ∧ cov W x x≤(W:Int)*(2*m) := by
  have mm : 4≤m := by rw [sq]; exact Nat.mul_le_mul pos pos
  constructor
  · have q : Quality W m (2*(m:Int)) (lead n) := by
      intro j lt
      have h := leadEnergy pos sq size lt
      dsimp only at h ⊢
      have fp : 1≤lead n j := by unfold lead; split <;> omega
      have w0 : 0<W := by rw [size]; exact Nat.mul_pos (by omega) (by omega)
      have w : (0:Int)<W := by omega
      have mul := Int.mul_pos w (show (0:Int)<m by omega)
      have more := Int.mul_le_mul fp fp (by decide) (by omega)
      have rhs := Int.mul_le_mul_of_nonneg_left more (show (0:Int)≤2*m by omega)
      have up := Int.mul_le_mul_of_nonneg_left rhs (Int.le_of_lt w)
      simp only [Int.mul_one] at up
      exact ⟨by omega,by omega,by omega⟩
    subst W
    exact family (by omega) q
  intro i hi
  dsimp only
  have p : 0<2*m := by omega
  have lt := (Nat.div_lt_iff_lt_mul p).mpr (show i<m*(2*m) by omega)
  rw [moments (lead n) p hi]
  exact leadEnergy pos sq size lt

#print axioms leadSums
#print axioms leadEnergy
#print axioms fixedRange
end Pulses
