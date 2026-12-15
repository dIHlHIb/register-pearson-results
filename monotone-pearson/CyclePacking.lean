import CycleOverlap
namespace CyclePacking
open VariationBudget TranslateRank
variable {f g q : Nat → Nat} {d n m i j b a : Nat}

def over (f : Nat → Nat) (a i : Nat) := if a≤f i then 1 else 0

theorem low (mean : total f d=m*m) (small : 2*m≤d) (mp : 0<m) :
    ∃ j, j<d ∧ 2*f j≤m := by
  apply Classical.byContradiction
  intro h
  have e := (rangeSum (fun j => 2*f j) d (s:=m+1) (k:=2*(m*m)) (by
    intro j hj
    have t : 2*f j>m := Nat.lt_of_not_ge (fun u => h ⟨j,hj,u⟩)
    have b : f j≤total f d := by
      have l := ScaleWindow.split f (j+1) (d-(j+1))
      rw [Nat.add_sub_of_le hj,total] at l; omega
    dsimp only; omega)).1
  rw [scale,mean] at e
  have r := Nat.mul_le_mul_right (m+1) small
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_assoc 2] at r
  omega

theorem passing (step : ∀ v, f v≤f (v+1)+b) (start : a≤f 0)
    (exit : f n<a) : ∃ i, a≤f i ∧ f i<a+b := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases z : f n<a
    · exact ih z
    have := step n
    exact ⟨n,by omega,by omega⟩

theorem layer (fp : Period d f) (qbit : ∀ i, i<d → q i≤1)
    (near : ∀ i, i<d → q i=1 → ∀ v, f v≤f (v+i)+b ∧ f (v+i)≤f v+b)
    (band : a+b≤f j) (upper : f j<a+2*b) :
    total q d+total (over f (a+3*b)) d≤total (over f a) d := by
  have w (A : Nat) : Period d (over f A) := by
    intro v; unfold over; rw [fp]
  rw [←move (w (a+3*b)) j,←move (w a) j,←plus]
  apply compare
  intro i hi
  have u := qbit i hi
  dsimp only [over]
  by_cases s : q i=1
  · have e := near i hi s j
    split <;> split <;> omega
  split <;> split <;> omega

theorem layers (fp : Period d f) (qbit : ∀ i, i<d → q i≤1)
    (near : ∀ i, i<d → q i=1 → ∀ v, f v≤f (v+i)+b ∧ f (v+i)≤f v+b)
    (step : ∀ v, f v≤f (v+1)+b) (exit : f n<a+b)
    (limit : a+j*(3*b)≤f 0) :
    j*total q d≤total (over f a) d := by
  induction j generalizing a with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_mul] at limit
    obtain ⟨i,l,u⟩ := passing (a:=a+b) step (by omega) exit
    have z := layer fp qbit near l (by omega)
    have r := ih (a:=a+3*b) (by omega) (by omega)
    rw [Nat.succ_mul]; omega

theorem cyclic (period : Period d f) (bits : ∀ i, f i≤1)
    (qb : ∀ i, i<d → q i≤1) (one : mismatch d f 1≤b)
    (near : ∀ i, i<d → q i=1 → mismatch d f i≤b)
    (mp : m=total f d) (bp : 0<b) (rare : 2*m≤d) (large : 6*b≤m) :
    total q d≤24*b := by
  let z := corr d f
  have s : total z d=m*m := by rw [mp]; exact corrSum period
  have zp : z 0=m := by
    rw [mp]
    apply same
    intro i _
    have r := bits i
    rcases (show f i=0 ∨ f i=1 by omega) with e|e <;> simp [e]
  obtain ⟨n,_,l⟩ := low s rare (by omega)
  let a := (m+1)/2
  let k := m/(6*b)
  have d₁ : k*(6*b)≤m := Nat.div_mul_le_self _ _
  have d₂ : m<(k+1)*(6*b) := (Nat.div_lt_iff_lt_mul (by omega : 0<6*b)).mp
    (show m/(6*b)<k+1 by unfold k; omega)
  have ba : 6*b≤k*(6*b) := Nat.le_mul_of_pos_left _
    ((Nat.le_div_iff_mul_le (by omega : 0<6*b)).mpr (by simpa using large))
  have e := layers (f:=z) (q:=q) (a:=a) (j:=k) (n:=n) (b:=b)
    (corrPeriod period) qb
    (fun i hi v j => corrStep period bits j i (near i hi v))
    (fun j => (corrStep period bits j 1 one).1)
    (by unfold a; omega)
    (by rw [zp]; unfold a; rw [show k*(6*b)=2*(k*(3*b)) by
          rw [show (6:Nat)=2*3 by decide]; ac_rfl] at d₁; omega)
  have p : m*total (over z a) d≤2*(m*m) := by
    rw [←s,←scale,←scale]
    apply compare
    intro i _
    unfold over a; split <;> simp <;> omega
  have r : total (over z a) d ≤ 2*m := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0<m)
    rw [Nat.mul_left_comm m]; exact p
  rw [Nat.succ_mul] at d₂
  apply Nat.le_of_mul_le_mul_left _ (by unfold k; exact
    (Nat.le_div_iff_mul_le (by omega : 0<6*b)).mpr (by simpa using large) : 0<k)
  rw [show k*(24*b)=4*(k*(6*b)) by rw [show (24:Nat)=4*6 by decide]; ac_rfl]
  omega

#print axioms cyclic
end CyclePacking
