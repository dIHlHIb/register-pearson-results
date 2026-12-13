import PulseMass
namespace Pulses
open BlockError MarginRaw CorrelationKernel

/-- Scale R bounds the sum of squares relative to the newest pulse.
    The template energy contributes exactly L. -/
def Quality (W u : Nat) (R : Int) (f : Seq) :=
  ∀ j, j<u → 0<f j ∧
    let E := (W:Int)*total (j+1) (fun i => f i*f i)-total (j+1) f*total (j+1) f
    0<E ∧ E≤(W:Int)*(R*(f j*f j))

theorem growth (j : Nat) :
    0<(2:Int)^j ∧ 0≤total (j+1) (fun i => (2:Int)^i) ∧
    total (j+1) (fun i => (2:Int)^i)≤2*(2:Int)^j ∧
    (2:Int)^j*2^j≤total (j+1) (fun i => (2:Int)^i*2^i) ∧
    total (j+1) (fun i => (2:Int)^i*2^i)≤2*((2:Int)^j*2^j) := by
  induction j with
  | zero => decide
  | succ j ih =>
    have sq := Int.mul_pos ih.1 ih.1
    have e : (2:Int)^(j+1)*2^(j+1)=4*(2^j*2^j) := by
      rw [Int.pow_succ,show (4:Int)=2*2 by decide]
      ac_rfl
    simp only [total.eq_2 _ (j+1)]
    rw [e,Int.pow_succ]
    omega

theorem geometric {W u : Nat} (wp : 5≤W) : Quality W u 2 (fun i => (2:Int)^i) := by
  intro j _
  obtain ⟨pos,lo,hi,low,up⟩ := growth j
  refine ⟨pos,?_⟩
  dsimp only
  have gain := Int.mul_pos pos pos
  have scale := Int.mul_le_mul_of_nonneg_left low (show (0:Int)≤W by omega)
  have factor := Int.mul_le_mul_of_nonneg_right (show (5:Int)≤W by omega) (Int.le_of_lt gain)
  have upper := Int.mul_le_mul_of_nonneg_left up (show (0:Int)≤W by omega)
  have cost := Int.mul_le_mul hi hi lo (by omega)
  rw [show (2:Int)*2^j*(2*2^j)=4*(2^j*2^j) by rw [show (4:Int)=2*2 by decide]; ac_rfl] at cost
  have := Int.mul_nonneg lo lo
  omega

theorem uniform {W u : Nat} (wp : u<W) : Quality W u u (fun _ => 1) := by
  have eq (j : Nat) : total j (fun _ => 1)=(j:Int) := by
    induction j with
    | zero => rfl
    | succ j ih => simp [total,ih]
  intro j hj
  refine ⟨by exact Int.zero_lt_one,?_⟩
  simp only [Int.one_mul,Int.mul_one,eq]
  have := Int.mul_lt_mul_of_pos_right (show ((j+1:Nat):Int)<W by omega)
    (show (0:Int)<((j+1:Nat):Int) by omega)
  have := Int.mul_le_mul_of_nonneg_left (show ((j+1:Nat):Int)≤u by omega)
    (show (0:Int)≤W by omega)
  have := Int.mul_nonneg (show (0:Int)≤((j+1:Nat):Int) by omega)
    (show (0:Int)≤((j+1:Nat):Int) by omega)
  omega

def MarginZero (x y : Seq) (W : Nat) (R : Int) (i : Nat) :=
  let C := cov W (shift x i) y
  let E := energy x y W i
  0<E ∧ E≤R*(C*C)

theorem window {W u L m i : Nat} {R : Int} {f : Seq}
    (shape : W=u*L) (length : L=2*m) (pos : 0<L) (fit : L≤W) (hi : i<W)
    (ok : Quality W u R f) :
    MarginZero (train W L f) (wave W L) W (R*L) i ∧
    (accepted (train W L f) (wave W L) W 0 1 i=true ↔ i%2=0) := by
  obtain ⟨fp,quality⟩ := ok (i/L) ((Nat.div_lt_iff_lt_mul pos).mpr (by omega))
  obtain ⟨a,b⟩ := pattern length fit
  let X := shift (train W L f) i
  let Y := wave W L
  have yy : cov W Y Y=(W:Int)*L := by rw [cov,b,a,Int.zero_mul,Int.sub_zero]
  have xy : cov W X Y=(W:Int)*(f (i/L)*(if i%2=0 then 1 else -1)) := by
    rw [cov,a,Int.mul_zero,Int.sub_zero]
    exact congrArg (fun z => (W:Int)*z) (inner f length pos fit i)
  have wp : (0:Int)<W := by omega
  have lp : (0:Int)<L := by omega
  have pp := Int.mul_pos wp fp
  have square : cov W X Y*cov W X Y=(W:Int)*W*(f (i/L)*f (i/L)) := by
    rw [xy]
    split
    · simp only [Int.mul_one]; ac_rfl
    rw [Int.mul_neg,Int.mul_one,Int.mul_neg,Int.neg_mul_neg]; ac_rfl
  constructor
  · change 0<cov W X X*cov W Y Y ∧ cov W X X*cov W Y Y≤R*L*(cov W X Y*cov W X Y)
    have ex := moments f pos hi
    unfold X
    rw [ex,yy]
    unfold X at square
    rw [square]
    refine ⟨Int.mul_pos quality.1 (Int.mul_pos wp lp),?_⟩
    apply Int.le_trans (Int.mul_le_mul_of_nonneg_right quality.2
      (Int.le_of_lt (Int.mul_pos wp lp)))
    suffices h : (W:Int)*(R*(f (i/L)*f (i/L)))*(W* (L:Int)) = R*L*((W:Int)*W*(f (i/L)*f (i/L))) by rw [h]; exact Int.le_refl _
    ac_rfl
  · change MarginGap.test 0 1 _ (6*cov W X Y)=true ↔ _
    simp only [MarginGap.test,Int.mul_zero,Int.zero_mul,Int.one_mul,Int.sub_zero,
      Bool.and_eq_true,decide_eq_true_eq,xy]
    split
    · rename_i yes
      simp only [Int.mul_one]
      have p : (0:Int)<6*((W:Int)*f (i/L)) := by omega
      have := Int.mul_pos p p
      omega
    · simp only [Int.mul_neg,Int.mul_one]
      omega
#print axioms geometric
#print axioms uniform
#print axioms window
end Pulses
