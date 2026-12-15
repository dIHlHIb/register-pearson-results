import BitConcentration
namespace TranslateRank
open VariationBudget
variable {f g : Nat → Nat} {e s n m i j k h : Nat}

def tick (a : Nat) := if a=0 then 0 else 1
def count (f : Nat → Nat) (n : Nat) := total (fun j => tick (f j)) n

theorem rangeSum (f : Nat → Nat) (n : Nat)
    (h : ∀ i, i<n → s≤f i ∧ f i≤k) :
    n*s≤total f n ∧ total f n≤n*k := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have := ih (fun i hi => h i (by omega))
    have := h n (by omega)
    rw [total,Nat.succ_mul,Nat.succ_mul]; omega

theorem countLen (f : Nat → Nat) (n : Nat) : count f n≤n := by
  have := rangeSum (s:=0) (k:=1) (fun i => tick (f i)) n
    (by intro i _; dsimp only [tick]; split <;> omega)
  simpa only [Nat.mul_one] using this.2

theorem splitCount (f : Nat → Nat) (a b : Nat) :
    count f (a+b)=count f a+count (fun j => f (a+j)) b :=
  ScaleWindow.split _ _ _

def Rising (f : Nat → Nat) (n : Nat) :=
  ∀ i j, i<j → j<n → 0<f i → 0<f j → f i<f j

theorem pack (p : Rising f n) (hi : ∀ i, i<n → f i≤s) : count f n≤s := by
  induction n generalizing s with
  | zero => simp [count,total]
  | succ n ih =>
    have q : Rising f n := fun i j l u => p i j l (by omega)
    change count f n+tick (f n)≤s
    have a := hi n (by omega)
    by_cases z : f n=0
    · have := ih q (s:=s) (fun i l => hi i (by omega))
      simp [tick,z,this]
    have b := ih q (s:=s-1) (by
      intro i l
      by_cases w : f i=0
      · omega
      have := p i n l (by omega) (by omega) (by omega)
      omega)
    unfold tick; split <;> omega

theorem rank (p : Rising f n) (hi : ∀ i, i<n → f i≤s) (err : n≤count f n+e)
    (l : j<n) : f j≤s+e+j+1-n := by
  by_cases z : f j=0
  · omega
  let b := fun u => f (j+1+u)
  let t := n-(j+1)
  have q : Rising b t := by
    intro u v a d
    exact p (j+1+u) (j+1+v) (by omega) (by unfold t at d; omega)
  let v := fun i => b i-f j
  have lt (i) (a : i<t) (w : 0<b i) : f j<b i :=
    p j (j+1+i) (by omega) (by unfold t at a; omega) (by omega) w
  have r : Rising v t := by
    intro i u a d g h
    unfold v at *
    have := q i u a d (by omega) (by omega)
    omega
  have y := pack (s:=s-f j) r (by
    intro i a
    have h : b i≤s := hi (j+1+i) (by unfold t at a; omega)
    unfold v; omega)
  have eq : count b t=count v t := by
    have h : ∀ l, l≤t → count b l=count v l := by
      intro m hm
      induction m with
      | zero => rfl
      | succ m ih =>
        change count b m+tick (b m)=count v m+tick (v m)
        rw [ih (by omega)]
        by_cases a : b m=0
        · simp [v,a]
        have := lt m (by omega) (by omega)
        unfold tick v; split <;> split <;> omega
    exact h t (by omega)
  have a : count f n=count f (j+1)+count b t := by
    rw [←show j+1+t=n by unfold t; omega] -- only n is rewritten
    exact splitCount _ _ _
  have := countLen f (j+1)
  have := hi j l
  omega

theorem plus (f g : Nat → Nat) (n : Nat) :
    total (fun i => f i+g i) n=total f n+total g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total,total,total,ih]; omega

theorem exchange (f : Nat → Nat → Nat) (n m : Nat) :
    total (fun i => total (f i) m) n=total (fun j => total (fun i => f i j) n) m := by
  induction n with
  | zero =>
    have a := rangeSum (s:=0) (k:=0) (fun _ => 0) m (by simp)
    simp only [total]; omega
  | succ n ih =>
    rw [total,ih]
    exact (plus (fun j => total (fun i => f i j) n) (f n) m).symm

/-- Positive entries are ranks in the target set, zero represents a miss.
Rows are translations of the same sorted source set. -/
theorem translate (a : Nat → Nat → Nat) (long : 2*e+1≤m)
    (rows : ∀ i, i<n → Rising (a i) m)
    (cols : ∀ j, j<m → Rising (fun i => a i j) n)
    (cap : ∀ i, i<n → ∀ j, j<m → a i j≤s)
    (err : ∀ i, i<n → m≤count (a i) m+e) :
    n≤2*(s+3*e+1-m) := by
  let l := 2*e+1
  have low (i) (h : i<n) : e+1≤count (a i) l := by
    have w := splitCount (a i) l (m-l)
    rw [Nat.add_sub_of_le long] at w
    have := err i h
    have := countLen (fun j => a i (l+j)) (m-l)
    unfold l at *; omega
  have high (j) (u : j<l) : count (fun i => a i j) n≤s+3*e+1-m := by
    have b : j<m := by omega
    apply pack (cols _ b)
    intro i h
    have := rank (rows i h) (cap i h) (err i h) b
    unfold l at u; omega
  have x := (rangeSum (s:=e+1) (k:=l) (fun i => count (a i) l) n
    (fun i h => ⟨low i h,countLen _ _⟩)).1
  have y := (rangeSum (s:=0) (k:=s+3*e+1-m) (fun j => count (fun i => a i j) n) l
    (fun j h => ⟨by omega,high j h⟩)).2
  have b := exchange (fun i j => tick (a i j)) n l
  change total (fun i => count (a i) l) n=total (fun j => count (fun i => a i j) n) l at b
  apply Nat.le_of_mul_le_mul_right _ (show 0<e+1 by omega)
  rw [show 2*(s+3*e+1-m)*(e+1)=(2*(e+1))*(s+3*e+1-m) by ac_rfl]
  exact Nat.le_trans (Nat.le_trans x (Nat.le_of_eq b))
    (Nat.le_trans y (Nat.mul_le_mul_right _ (by unfold l; omega)))

#print axioms rank
#print axioms translate
end TranslateRank
