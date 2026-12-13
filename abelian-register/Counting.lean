import Std
/-!
Finite counting lower bound for independent local encoders, SELECTOR §2.
Inputs are full cubes of side n+1. The u tested coordinates come first by
renaming. Position, fixed coins and a table of posterior samples can all
be included in the finite index i. All bounds are integer counts.
-/
namespace Counting

def count : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => count n f + f n

theorem add (n : Nat) (f g : Nat → Nat) :
    count n (fun i => f i + g i) = count n f + count n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [count,count,count,ih]; omega

theorem scale (n c : Nat) (f : Nat → Nat) :
    count n (fun i => c*f i) = c*count n f := by
  induction n with
  | zero => simp [count]
  | succ n ih => rw [count,count,ih,Nat.mul_add]

theorem const (n c : Nat) : count n (fun _ => c) = n*c := by
  induction n with
  | zero => simp [count]
  | succ n ih => rw [count,ih,Nat.succ_mul]

theorem mono (n : Nat) (f g : Nat → Nat) (h : ∀ i, i<n → f i ≤ g i) :
    count n f ≤ count n g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [count,count]
    exact Nat.add_le_add (ih fun i hi => h i (by omega)) (h n (by omega))

theorem single (n i : Nat) (f : Nat → Nat) (hi : i<n) : f i ≤ count n f := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [count]
    by_cases e : i=n
    · rw [e]; omega
    have := ih (by omega)
    omega

theorem transpose (m n : Nat) (f : Nat → Nat → Nat) :
    count m (fun i => count n (f i)) = count n (fun j => count m (fun i => f i j)) := by
  induction m with
  | zero => simp [count,const]
  | succ m ih => simp only [count]; rw [ih,add]

abbrev Input := Nat → Nat

def push (a : Nat) (x : Input) : Input
  | 0 => a
  | j+1 => x j

def cube (s : Nat) : Nat → (Input → Nat) → Nat
  | 0, f => f (fun _ => 0)
  | r+1, f => count s fun a => cube s r fun x => f (push a x)

theorem cube_const (s r b : Nat) : cube s r (fun _ => b) = s^r*b := by
  induction r with
  | zero => simp [cube]
  | succ r ih => simp only [cube,ih,const,Nat.pow_succ]; ac_rfl

theorem cube_add (s r : Nat) (f g : Input → Nat) :
    cube s r (fun x => f x + g x) = cube s r f + cube s r g := by
  induction r generalizing f g with
  | zero => rfl
  | succ r ih => simp only [cube,ih]; rw [add]

theorem cube_mono (s r : Nat) (f g : Input → Nat) (h : ∀ x, f x ≤ g x) :
    cube s r f ≤ cube s r g := by
  induction r generalizing f g with
  | zero => exact h _
  | succ r ih =>
    simp only [cube]
    exact mono _ _ _ fun _ _ => ih _ _ fun _ => h _

theorem cube_exchange (s r n : Nat) (f : Input → Nat → Nat) :
    cube s r (fun x => count n (f x)) = count n (fun i => cube s r (fun x => f x i)) := by
  induction n with
  | zero => simp [count,cube_const]
  | succ n ih => simp only [count]; rw [cube_add,ih]

def near (d x y : Nat) := if x ≤ y+d ∧ y ≤ x+d then 1 else 0

theorem interval (s d y : Nat) :
    count s (fun x => near d x y) = min s (y+d+1) - min s (y-d) := by
  induction s with
  | zero => simp [count]
  | succ s ih =>
    rw [count,ih]
    unfold near
    split <;> omega

def hit (d : Nat) : Nat → Input → Input → Nat
  | 0, _, _ => 1
  | u+1, x, y => if near d (x 0) (y 0) = 1 then
      hit d u (fun j => x (j+1)) (fun j => y (j+1)) else 0

theorem volume (s d u v : Nat) (y : Input) :
    cube s (u+v) (fun x => hit d u x y) ≤ (2*d+1)^u*s^v := by
  induction u generalizing y with
  | zero => simp [hit,cube_const]
  | succ u ih =>
    rw [Nat.succ_add,cube]
    let V := (2*d+1)^u*s^v
    have h := mono s (fun a => cube s (u+v) (fun x => hit d (u+1) (push a x) y))
      (fun a => V * near d a (y 0)) (fun a _ => by
        by_cases eq : near d a (y 0) = 1
        · simp only [hit,push,eq,if_true,Nat.mul_one]
          exact ih (fun j => y (j+1))
        simp only [hit,push,eq,if_false,cube_const,Nat.mul_zero]
        omega)
    apply Nat.le_trans h
    rw [scale,interval]
    have lim : min s (y 0+d+1)-min s (y 0-d) ≤ 2*d+1 := by omega
    apply Nat.le_trans (Nat.mul_le_mul_left V lim)
    rw [Nat.pow_succ]
    unfold V
    exact Nat.le_of_eq (by ac_rfl)

def miss (d j : Nat) (x y : Input) := 1-near d (x j) (y j)

theorem shift (u : Nat) (f : Nat → Nat) :
    count (u+1) f = f 0 + count u (fun j => f (j+1)) := by
  induction u with
  | zero => simp [count]
  | succ u ih => rw [count,ih]; exact Nat.add_assoc _ _ _

theorem union_bound (d u : Nat) (x y : Input) :
    1 ≤ hit d u x y + count u (fun j => miss d j x y) := by
  induction u generalizing x y with
  | zero => simp [hit]
  | succ u ih =>
    rw [shift,hit]
    have h := ih (fun j => x (j+1)) (fun j => y (j+1))
    simp only [miss] at h ⊢
    have hn : near d (x 0) (y 0) ≤ 1 := by unfold near; split <;> omega
    split <;> omega

structure Code (M : Nat) where
  send : Input → Nat
  fits : ∀ x, send x < M
  decode : Nat → Input

variable {M : Nat}

def losses (s r d : Nat) (C : Code M) (j : Nat) :=
  cube s r (fun x => miss d j x (C.decode (C.send x)))

theorem single_code (s u v d : Nat) (C : Code M) :
    s^(u+v) ≤ M*((2*d+1)^u*s^v) + count u (losses s (u+v) d C) := by
  let r := u+v
  have h := cube_mono s r (fun _ => 1)
    (fun x => (count M (fun i => hit d u x (C.decode i))) +
       count u (fun j => miss d j x (C.decode (C.send x)))) (fun x =>
    Nat.le_trans (union_bound d u x (C.decode (C.send x)))
      (Nat.add_le_add_right (single M (C.send x) (fun i => hit d u x (C.decode i)) (C.fits x)) _))
  rw [cube_const,Nat.mul_one,cube_add,cube_exchange,cube_exchange] at h
  have upper := mono M (fun i => cube s r (fun x => hit d u x (C.decode i)))
    (fun _ => (2*d+1)^u*s^v) (fun i _ => volume s d u v _)
  rw [const] at upper
  exact Nat.le_trans h (Nat.add_le_add_right upper _)

/-- Count over any list of deterministic local tables, indexed by i.
For posterior resampling, give every possible message an independent sample
from its fibre, then average over these tables and over the sender index.
B bounds the number of misses per tested coordinate across this experiment. -/
theorem message_bound (s u v d N B : Nat) (protocol : Nat → Code M)
    (few : ∀ j, j < u → count N (fun i => losses s (u+v) d (protocol i) j) ≤ B) :
    N*s^(u+v) ≤ N*(M*((2*d+1)^u*s^v)) + u*B := by
  have h := mono N (fun _ => s^(u+v))
    (fun i => M*((2*d+1)^u*s^v) + count u (losses s (u+v) d (protocol i)))
    (fun i _ => single_code s u v d (protocol i))
  rw [const,add,const,transpose] at h
  have g := mono u (fun j => count N (fun i => losses s (u+v) d (protocol i) j))
    (fun _ => B) few
  rw [const] at g
  exact Nat.le_trans h (Nat.add_le_add_left g _)

#print axioms volume
#print axioms union_bound
#print axioms single_code
#print axioms message_bound
end Counting
