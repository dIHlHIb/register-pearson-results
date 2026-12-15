import StepSweep

/-! The text may be aperiodic. Only slices touched by template
    jumps and window endpoints must have a common period. -/
namespace StepSweep
open CorrelationKernel BlockError Coherent
variable {x y : Seq} {W p n : Nat}

def active (y : Seq) (W k : Nat) :=
  k=0 ∨ k=W ∨ d (endZero y W) k≠0

def slices (x y : Seq) (W n p : Nat) :=
  ∀ i, i+p<n → ∀ k, k≤W → active y W k → x (i+p+k)=x (i+k)

theorem byParts (x y : Seq) (W i : Nat) :
    dot x y W i-dot x y W (i+1) =
      total (W+1) (fun k => x (i+k)*d (endZero y W) k) := by
  simp only [d,Int.mul_sub]
  rw [Carrier.sub]
  have now : total (W+1) (fun k => x (i+k)*endZero y W k)=dot x y W i := by
    rw [total.eq_2,show endZero y W W=0 by simp [endZero],Int.mul_zero,Int.add_zero]
    exact congrSum _ _ _ (fun k h => by rw [endZero,if_pos h])
  have before : total (W+1) (fun k => x (i+k)*prev (endZero y W) k)=dot x y W (i+1) := by
    rw [Nat.add_comm W 1,splitSum 1 W,total,total,prev,Int.mul_zero,Int.zero_add,Int.zero_add]
    apply congrSum
    intro k h
    rw [Nat.add_comm 1 k,prev,endZero,if_pos h,←Nat.add_assoc,Nat.add_right_comm i k 1]
  rw [now,before]

def mass (x : Seq) (W i : Nat) := total W (fun k => x (i+k))

theorem boundary (x : Seq) (W i : Nat) :
    mass x W i-mass x W (i+1)=x i-x (i+W) := by
  have t := splitSum 1 W (fun k => x (i+k))
  rw [Nat.add_comm 1 W,total.eq_2 _ W,total,total,Nat.add_zero,Int.zero_add] at t
  unfold mass
  simp only [Nat.add_assoc] at t ⊢
  omega

theorem drift (f : Seq) (h : ∀ i, i+p<n → f (i+p)-f (i+p+1)=f i-f (i+1)) :
    ∀ i, i+p≤n → f (i+p)-f i=f p-f 0 := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    intro le
    rw [show i.succ+p=i+p+1 by omega]
    have := h i (by omega)
    have := ih (by omega)
    omega

def squared (x : Seq) : Seq := fun j => x j*x j
def momentsAt (x y : Seq) (W i : Nat) :=
  (dot x y W i,mass x W i,mass (squared x) W i)

def linearStep (f : Seq) (n p : Nat) :=
  ∀ i, i+p≤n → f (i+p)-f i=f p-f 0

theorem shifts (s : slices x y W n p) :
    linearStep (dot x y W) n p ∧ linearStep (mass x W) n p ∧
    linearStep (mass (squared x) W) n p := by
  have dotStep : ∀ i, i+p<n →
      dot x y W (i+p)-dot x y W (i+p+1)=dot x y W i-dot x y W (i+1) := by
    intro j hj
    rw [byParts,byParts]
    apply congrSum
    intro k hk
    by_cases e : d (endZero y W) k=0
    · simp [e]
    rw [s _ hj k (by omega) (Or.inr (Or.inr e))]
  have sumStep (u : Int → Int) : ∀ i, i+p<n →
      mass (u ∘ x) W (i+p)-mass (u ∘ x) W (i+p+1)=
      mass (u ∘ x) W i-mass (u ∘ x) W (i+1) := by
    intro j hj
    rw [boundary,boundary]
    have left := s j hj 0 (by omega) (Or.inl rfl)
    simp only [Nat.add_zero] at left
    simp only [Function.comp_apply,left,s _ hj W (Nat.le_refl W) (Or.inr (Or.inl rfl))]
  exact ⟨drift _ dotStep,drift _ (sumStep id),drift _ (sumStep (fun z => z*z))⟩

theorem affineBlock {f : Seq} (step : linearStep f n p) (i j : Nat)
    (le : i+j*p≤n) : f (i+j*p)=f i+(j:Int)*(f p-f 0) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_mul,←Nat.add_assoc] at le ⊢
    have := step _ le
    rw [Int.natCast_succ,Int.add_mul,Int.one_mul]
    have := ih (by omega)
    omega

theorem repeats (s : slices x y W n p)
    (reset : momentsAt x y W p=momentsAt x y W 0) (i : Nat) (le : i+p≤n) :
    momentsAt x y W (i+p)=momentsAt x y W i := by
  simp only [momentsAt,Prod.mk.injEq] at reset ⊢
  obtain ⟨a,b,c⟩ := shifts s
  have := a i le
  have := b i le
  have := c i le
  omega

theorem fold (s : slices x y W n p) (pos : 0<p)
    (reset : momentsAt x y W p=momentsAt x y W 0) (i : Nat) (le : i≤n) :
    momentsAt x y W i=momentsAt x y W (i%p) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h : i<p
    · rw [Nat.mod_eq_of_lt h]
    have z := repeats s reset (i-p) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at z
    rw [z,ih (i-p) (by omega) (by omega)]
    rw [←Nat.mod_eq_sub_mod (show p≤i by omega)]

#print axioms byParts
#print axioms drift
#print axioms repeats
#print axioms shifts
#print axioms affineBlock
#print axioms fold
end StepSweep
