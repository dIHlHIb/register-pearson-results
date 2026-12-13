import Std

/-! Strict positivity sampled at consecutive integers. A window with n edges
    has n+1 samples, including both endpoints. -/
namespace PieceSigns

def forward (f : Nat → Int) (i : Nat) : Int := f (i+1)-f i

def derivative : Nat → (Nat → Int) → Nat → Int
  | 0, f => f
  | d+1, f => derivative d (forward f)

def positive (f : Nat → Int) (i : Nat) : Bool := decide (0<f i)

def jump (a b : Bool) : Nat := if a=b then 0 else 1

def switches : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | n+1, s => switches n s + jump (s n) (s (n+1))

private theorem triangle (a b c : Bool) : jump a c ≤ jump a b + jump b c := by
  cases a <;> cases b <;> cases c <;> decide

private theorem jumpBound (a b : Bool) : jump a b ≤ 1 := by
  cases a <;> cases b <;> decide

/-- If the positivity status changes, it agrees with the sign of the
    increment at the arrival sample. This includes an arrival at zero. -/
private theorem edge (f : Nat → Int) (i : Nat) :
    jump (positive f i) (positive f (i+1)) +
    jump (positive f (i+1)) (positive (forward f) i) ≤
    jump (positive f i) (positive (forward f) i) := by
  by_cases a : 0<f i <;> by_cases b : 0<f (i+1) <;> by_cases c : 0<f (i+1)-f i <;>
    simp [jump,positive,forward,a,b,c] <;> omega

private theorem charged (f : Nat → Int) (n : Nat) :
    switches (n+1) (positive f) + jump (positive f (n+1)) (positive (forward f) n) ≤
      switches n (positive (forward f)) + jump (positive f 0) (positive (forward f) 0) := by
  induction n with
  | zero => simpa only [switches,Nat.zero_add] using edge f 0
  | succ n ih =>
    have step := edge f (n+1)
    have bridge := triangle (positive f (n+1)) (positive (forward f) n) (positive (forward f) (n+1))
    simp only [switches] at ih ⊢
    omega

theorem forwardBound (f : Nat → Int) (n : Nat) :
    switches (n+1) (positive f) ≤ switches n (positive (forward f)) + 1 := by
  have e := charged f n
  have h := jumpBound (positive f 0) (positive (forward f) 0)
  omega

private theorem constantBound (f : Nat → Int) (n : Nat)
    (flat : ∀ i, i+1≤n → forward f i=0) : switches n (positive f)=0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e := flat n (Nat.le_refl _)
    have eq : f (n+1)=f n := by unfold forward at e; omega
    rw [switches,ih (fun i hi => flat i (by omega))]
    simp [positive,jump,eq]

/-- At most d switches of strict positivity on an integer window when the
    (d+1)-st forward difference vanishes everywhere it is defined there. -/
theorem degreeBound (d n : Nat) (f : Nat → Int)
    (flat : ∀ i, i+(d+1)≤n → derivative (d+1) f i=0) :
    switches n (positive f) ≤ d := by
  induction d generalizing n f with
  | zero =>
    have z := constantBound f n flat
    omega
  | succ d ih =>
    cases n with
    | zero => exact Nat.zero_le _
    | succ n =>
      have e := ih n (forward f) (fun i hi => flat i (by omega))
      exact Nat.le_trans (forwardBound f n) (Nat.add_le_add_right e 1)

private theorem derivativeShift (d o : Nat) (f : Nat → Int) (i : Nat) :
    derivative d (fun j => f (o+j)) i=derivative d f (o+i) := by
  induction d generalizing f i with
  | zero => rfl
  | succ d ih => exact ih (forward f) i

theorem window (d o n : Nat) (f : Nat → Int)
    (flat : ∀ i, o≤i → i+(d+1)≤o+n → derivative (d+1) f i=0) :
    switches n (fun i => positive f (o+i)) ≤ d := by
  apply degreeBound d n (fun i => f (o+i))
  intro i hi
  rw [derivativeShift]
  exact flat _ (by omega) (by omega)

private theorem andEdge (a b c d : Bool) : jump (a && c) (b && d) ≤ jump a b + jump c d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem andBound (n : Nat) (s v : Nat → Bool) :
    switches n (fun i => s i && v i) ≤ switches n s + switches n v := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    have e := andEdge (s n) (s (n+1)) (v n) (v (n+1))
    simp only [switches]
    omega

theorem jointWindow (d e o n : Nat) (f g : Nat → Int)
    (ff : ∀ i, o≤i → i+(d+1)≤o+n → derivative (d+1) f i=0)
    (fg : ∀ i, o≤i → i+(e+1)≤o+n → derivative (e+1) g i=0) :
    switches n (fun i => positive f (o+i) && positive g (o+i)) ≤ d+e :=
  Nat.le_trans (andBound n (fun i => positive f (o+i)) (fun i => positive g (o+i)))
    (Nat.add_le_add (window d o n f ff) (window e o n g fg))

private def bit (b : Bool) : Nat := if b then 1 else 0

/-- Number of maximal nonempty true runs among the first n+1 samples. -/
def runs : Nat → (Nat → Bool) → Nat
  | 0, s => bit (s 0)
  | n+1, s => runs n s + bit (!s n && s (n+1))

private theorem runEdge (a b : Bool) :
    bit a + 2*bit (!a && b) = jump a b + bit b := by
  cases a <;> cases b <;> decide

theorem runCount (n : Nat) (s : Nat → Bool) :
    2*runs n s = switches n s + (if s 0 then 1 else 0) + (if s n then 1 else 0) := by
  change 2*runs n s = switches n s + bit (s 0) + bit (s n)
  induction n with
  | zero => simp [runs,switches,Nat.two_mul]
  | succ n ih =>
    have e := runEdge (s n) (s (n+1))
    simp only [runs,switches,Nat.mul_add]
    omega

theorem jointRuns (d e o n : Nat) (f g : Nat → Int)
    (ff : ∀ i, o≤i → i+(d+1)≤o+n → derivative (d+1) f i=0)
    (fg : ∀ i, o≤i → i+(e+1)≤o+n → derivative (e+1) g i=0) :
    runs n (fun i => positive f (o+i) && positive g (o+i)) ≤ (d+e+2)/2 := by
  have bound := jointWindow d e o n f g ff fg
  have endpoints := runCount n (fun i => positive f (o+i) && positive g (o+i))
  split at endpoints <;> split at endpoints <;> omega

#print axioms jointRuns
#print axioms degreeBound
#print axioms jointWindow
end PieceSigns
