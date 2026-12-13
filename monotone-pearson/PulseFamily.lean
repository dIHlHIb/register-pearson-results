import PulseSignal
namespace Pulses
open MarginRaw MarginRows CorrelationKernel PieceSigns

theorem alternating (n : Nat) (s : Nat → Bool) (rule : ∀ i, i≤n → (s i=true ↔ i%2=0)) :
    switches n s=n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [switches,ih (by intro i hi; exact rule i (by omega)),jump,if_neg]
    intro eq
    have a := rule n (by omega)
    rw [eq] at a
    have b := rule (n+1) (by omega)
    by_cases z : n%2=0
    · have := b.mp (a.mpr z); omega
    exact z (a.mp (b.mpr (by omega)))

structure Family (m : Nat) (x y : Seq) (R : Int) : Prop where
  text : Segments x (m*(2*m)-1+m*(2*m)) (2*m)
  pattern : Segments y (m*(2*m)) (2*(2*m))
  separated : ∀ i, i<m*(2*m) → MarginZero x y (m*(2*m)) R i
  alternatingTest : ∀ i, i<m*(2*m) → (accepted x y (m*(2*m)) 0 1 i=true ↔ i%2=0)
  count : outputs x y (m*(2*m)) (m*(2*m)-1) 0 1=m*m

theorem family {m : Nat} {R : Int} {f : Seq}
    (mp : 2≤m) (ok : Quality (m*(2*m)) m R f) :
    Family m (train (m*(2*m)) (2*m) f) (wave (m*(2*m)) (2*m)) (R*(2*m)) := by
  let W := m*(2*m)
  let x := train W (2*m) f
  let y := wave W (2*m)
  have fit : 2*m≤W := by
    have := Nat.mul_le_mul_right (2*m) mp
    unfold W; omega
  have h := sparse (u:=m) (W:=W) (L:=2*m) f (by omega) fit rfl
  have test (i) (hi : i<W) : accepted x y W 0 1 i=true ↔ i%2=0 :=
    (window rfl rfl (by omega) fit hi ok).2
  rw [show (R*(2*m))=R*((2*m:Nat):Int) by simp]
  refine ⟨h.1,h.2,fun i hi => (window rfl rfl (by omega) fit hi ok).1,test,?_⟩
  let p := accepted x y W 0 1
  have eq := alternating (W-1) p (fun i hi => test i (by omega))
  have a : p 0=true := (test 0 (by omega)).mpr rfl
  have size : W=2*(m*m) := by unfold W; ac_rfl
  have b : ¬p (W-1)=true := fun yes => by
    have := (test (W-1) (by omega)).mp yes
    omega
  have cnt := runCount (W-1) p
  rw [eq,if_pos a,if_neg b] at cnt
  change runs (W-1) p=m*m
  omega

theorem unrestricted (m : Nat) (mp : 2≤m) :
    Family m (train (m*(2*m)) (2*m) (fun i => (2:Int)^i))
      (wave (m*(2*m)) (2*m)) (4*m) := by
  have wide := Nat.mul_le_mul_right (2*m) mp
  have h := family mp (geometric (by omega))
  rw [←Int.mul_assoc,show (2:Int)*2=4 by decide] at h
  exact h

theorem smallAlphabet (m : Nat) (mp : 2≤m) :
    Family m (train (m*(2*m)) (2*m) (fun _ => 1))
      (wave (m*(2*m)) (2*m)) ((m:Int)*(2*m)) := by
  have := Nat.mul_le_mul_right (2*m) mp
  exact family mp (uniform (by omega))
#print axioms unrestricted
#print axioms smallAlphabet
end Pulses
