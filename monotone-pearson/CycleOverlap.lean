import TranslateRank
namespace CyclePacking
open VariationBudget TranslateRank
variable {f g : Nat → Nat} {d n m i j b : Nat}

def Period (d : Nat) (f : Nat → Nat) := ∀ a, f (a+d)=f a

theorem move (h : Period d f) (v : Nat) : total (fun i => f (v+i)) d=total f d := by
  induction v with
  | zero => simp
  | succ v ih =>
    have z := ScaleWindow.split (fun i => f (v+i)) 1 d
    rw [Nat.add_comm 1 d,total,ih] at z
    simp only [total,Nat.add_zero,h v,Nat.zero_add,←Nat.add_assoc] at z
    omega

theorem compare (n : Nat) (f g : Nat → Nat) (p : ∀ j, j<n → f j≤g j) :
    total f n≤total g n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [total,total]
    exact Nat.add_le_add (ih (fun j h => p j (by omega))) (p _ (by omega))

theorem same (n : Nat) (f g : Nat → Nat) (p : ∀ j, j<n → f j=g j) :
    total f n=total g n :=
  Nat.le_antisymm (compare _ _ _ (fun i h => Nat.le_of_eq (p i h)))
    (compare _ _ _ (fun i h => Nat.le_of_eq (p i h).symm))

theorem scale (n : Nat) (f : Nat → Nat) (u : Nat) :
    total (fun i => u * f i) n=u*total f n := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,ih,total,Nat.mul_add]

theorem constant (n u : Nat) : total (fun _ => u) n=n*u := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,ih,Nat.succ_mul]

def corr (d : Nat) (f : Nat → Nat) (v : Nat) := total (fun j => f j*f (v+j)) d
def mismatch (d : Nat) (f : Nat → Nat) (v : Nat) :=
  total (fun j => if f j=f (v+j) then 0 else 1) d

theorem corrPeriod (p : Period d f) : Period d (corr d f) := by
  intro v
  apply same
  intro j _
  rw [show v+d+j=v+j+d by omega,p]

theorem corrSum (p : Period d f) : total (corr d f) d=total f d*total f d := by
  unfold corr
  rw [exchange (fun i j => f j*f (i+j))]
  rw [←scale]
  apply same
  intro j _
  rw [scale,Nat.mul_comm]
  have eq := move p j
  simpa only [Nat.add_comm j,eq] using congrArg (fun a => a*f j) eq

theorem corrStep (p : Period d f) (bits : ∀ i, f i≤1) (v i : Nat)
    (h : mismatch d f i ≤ b) :
    corr d f v ≤ corr d f (v+i)+b ∧ corr d f (v+i) ≤ corr d f v+b := by
  let w := fun j => if f j=f (i+j) then 0 else 1
  have wp : Period d w := by intro a; simp only [w,←Nat.add_assoc i,p a,p (i+a)]
  have m : total (fun j => w (v+j)) d ≤ b := by rw [move wp v]; exact h
  let a := fun j => f j*f (v+j)
  let c := fun j => f j*f (v+i+j)
  have each (j) : a j≤c j+w (v+j) ∧ c j≤a j+w (v+j) := by
    unfold a c w
    have u := Nat.mul_le_mul (bits j) (bits (v+j))
    have t := Nat.mul_le_mul (bits j) (bits (v+i+j))
    rw [show i+(v+j)=v+i+j by omega]
    split
    · rename_i l; rw [l]; omega
    omega
  change total a d≤total c d+b ∧ total c d≤total a d+b
  constructor
  · apply Nat.le_trans _ (Nat.add_le_add_left m _)
    rw [←plus]
    exact compare _ _ _ (fun j _ => (each j).1)
  apply Nat.le_trans _ (Nat.add_le_add_left m _)
  rw [←plus]
  exact compare _ _ _ (fun j _ => (each j).2)

#print axioms corrStep
#print axioms corrSum
end CyclePacking
