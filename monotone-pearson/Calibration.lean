import Std

/-! Exact calibration for a strict positive Pearson threshold, using only
    integer arithmetic. Energies can be increased in steps of four. -/
namespace Calibration

def extra (A B C Y : Nat) : Nat :=
  4*((B*C^2-A*Y+4*A-1)/(4*A))

private theorem rounded (A B C Y : Nat) (pos : 0<A) :
    B*C^2-A*Y ≤ A*extra A B C Y ∧ A*extra A B C Y < B*C^2-A*Y+4*A := by
  let gap := B*C^2-A*Y
  have unit : 0 < 4*A := by omega
  have qr := Nat.div_add_mod (gap+4*A-1) (4*A)
  have rem := Nat.mod_lt (gap+4*A-1) unit
  change gap ≤ A*(4*((gap+4*A-1)/(4*A))) ∧
    A*(4*((gap+4*A-1)/(4*A))) < gap+4*A
  rw [Nat.mul_left_comm A 4, ← Nat.mul_assoc 4 A]
  omega

private theorem expand4 (B C : Nat) :
    B*(C+4)^2 = B*C^2 + 8*(B*C) + 16*B := by
  simp only [Nat.pow_two, Nat.mul_add, Nat.add_mul]
  rw [show B*(C*4) = 4*(B*C) by ac_rfl,
      show B*(4*C) = 4*(B*C) by ac_rfl,
      show B*(4*4) = 16*B by change _ = (4*4)*B; ac_rfl]
  omega

/-- The ceiling is inclusive at the lower threshold and leaves strict
    room at the upper threshold, including the A=2*B*C case. -/
theorem bracket (A B C Y : Nat) (pos : 0<A) (low : A*Y < B*C^2)
    (spacing : A ≤ 2*(B*C)) :
    0 < extra A B C Y ∧ extra A B C Y % 4 = 0 ∧
    B*C^2 ≤ A*(Y+extra A B C Y) ∧ A*(Y+extra A B C Y) < B*(C+4)^2 := by
  obtain ⟨left,right⟩ := rounded A B C Y pos
  have epos : 0 < extra A B C Y := by
    by_cases e : extra A B C Y = 0
    · rw [e, Nat.mul_zero] at left; omega
    · omega
  refine ⟨epos, by simp [extra], ?_⟩
  rw [Nat.mul_add, expand4]
  omega

private theorem collect (z x y : Nat) : (z*x)*(z*y) = (z*z)*(x*y) := by ac_rfl

/-- The hypotheses used by the monotone construction imply the two
    threshold prerequisites and the available filler budget. -/
theorem bounds (V E X Y : Nat) (large : 10^10 ≤ V)
    (emark : 4 ≤ E) (esmall : E+4 ≤ V/1000000)
    (xlo : V ≤ X) (xhi : X ≤ V+V/1000000)
    (ylo : V ≤ Y) (yhi : Y ≤ V+V/1000000) :
    let C := V+E-4
    let A := 9999^2*X
    let B := 10000^2
    0 < A ∧ A*Y < B*C^2 ∧ A ≤ 2*(B*C) ∧ extra A B C Y ≤ V/4500 := by
  intro C A B
  have million := Nat.mul_div_le V 1000000
  have vpos : 0 < V := by change 10000000000 ≤ V at large; omega
  have vc : V ≤ C := by unfold C; omega
  have cpos : 0 < C := by omega
  have apos : 0 < A := by change 0 < 99980001*X; omega
  have sx : 9999*X < 10000*C := by omega
  have sy : 9999*Y ≤ 10000*C := by omega
  have low : A*Y < B*C^2 := by
    calc A*Y = (9999*X)*(9999*Y) := by
           unfold A; rw [Nat.pow_two]; ac_rfl
         _ ≤ (9999*X)*(10000*C) := Nat.mul_le_mul_left _ sy
         _ < (10000*C)*(10000*C) := Nat.mul_lt_mul_of_pos_right sx (by omega)
         _ = B*C^2 := by unfold B; rw [Nat.pow_two, Nat.pow_two]; ac_rfl
  have spacing : A ≤ 2*(B*C) := by change 99980001*X ≤ 2*(100000000*C); omega
  refine ⟨apos,low,spacing,?_⟩
  -- A slightly relaxed 1.00001 upper factor keeps the arithmetic small.
  have crest : 100000*C ≤ 100001*V := by unfold C; omega
  have square := Nat.mul_le_mul crest crest
  rw [collect 100000 C C, collect 100001 V V] at square
  change 10000000000*(C*C) ≤ 10000200001*(V*V) at square
  have upper : B*C^2 ≤ 100002001*(V*V) := by
    rw [Nat.pow_two C]
    change 100000000*(C*C) ≤ _
    omega
  have lower : 99980001*(V*V) ≤ A*Y := by
    change _ ≤ (99980001*X)*Y
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul xlo ylo)
  have gap : B*C^2-A*Y ≤ 22000*(V*V) := by omega
  let e := extra A B C Y
  have price : A*(e-4) ≤ B*C^2-A*Y := by
    have raw := (rounded A B C Y apos).2
    change A*e < B*C^2-A*Y+4*A at raw
    rw [Nat.mul_sub, Nat.mul_comm A 4]
    omega
  have units : 99980001*(e-4) ≤ 22000*V := by
    apply Nat.le_of_mul_le_mul_right _ vpos
    calc 99980001*(e-4)*V = (99980001*V)*(e-4) := by ac_rfl
         _ ≤ A*(e-4) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 99980001 xlo)
         _ ≤ 22000*(V*V) := Nat.le_trans price gap
         _ = (22000*V)*V := by ac_rfl
  change e ≤ V/4500
  apply (Nat.le_div_iff_mul_le (by decide : 0<4500)).mpr
  change 10000000000 ≤ V at large
  omega

/-- Numerical calibration with the exact constants used in the encoder. -/
theorem calibrated (V E X Y : Nat) (large : 10^10 ≤ V)
    (emark : 4 ≤ E) (esmall : E+4 ≤ V/1000000)
    (xlo : V ≤ X) (xhi : X ≤ V+V/1000000)
    (ylo : V ≤ Y) (yhi : Y ≤ V+V/1000000) :
    let C := V+E-4
    let A := 9999^2*X
    let B := 10000^2
    let e := extra A B C Y
    0<e ∧ e%4=0 ∧ e ≤ V/4500 ∧ B*C^2 ≤ A*(Y+e) ∧ A*(Y+e) < B*(V+E)^2 := by
  intro C A B e
  obtain ⟨pos,low,spacing,cap⟩ := bounds V E X Y large emark esmall xlo xhi ylo yhi
  obtain ⟨ep,mod4,lo,hi⟩ := bracket A B C Y pos low spacing
  rw [show C+4=V+E by unfold C; omega] at hi
  exact ⟨ep,mod4,cap,lo,hi⟩

#print axioms bracket
#print axioms bounds
#print axioms calibrated
end Calibration
