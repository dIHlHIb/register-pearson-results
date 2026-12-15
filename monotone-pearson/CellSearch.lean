import DriftCell

/-! Integer convex search, including equality and constant cells. -/
namespace CellSearch
open StepSweep
variable {f : Nat → Int} {n i j k l r : Nat} {t : Int}

/-- First true index in a closed interval. The right endpoint serves
as fallback when all preceding tests are false. -/
def first (p : Nat → Bool) (l r : Nat) : Nat :=
  if l<r then
    let m := (l+r)/2
    if p m then first p l m else first p (m+1) r
  else r
termination_by r-l
decreasing_by all_goals omega

theorem firstSpec {p : Nat → Bool} (h : l≤r) (top : p r=true)
    (mono : ∀ i j, l≤i → i≤j → j≤r → p i=true → p j=true) :
    l≤first p l r ∧ first p l r≤r ∧
    ∀ i, l≤i → i≤r → (p i=true ↔ first p l r≤i) := by
  generalize e : r-l=w
  induction w using Nat.strongRecOn generalizing l r with
  | ind w ih =>
    rw [first]
    split
    · dsimp only
      split
      · rename_i b
        obtain ⟨a,c,u⟩ := ih _ (by omega) (l:=l) (r:=(l+r)/2) (by omega) b
          (fun i j x y z => mono i j x y (by omega)) rfl
        refine ⟨a,by omega,fun i x y => ?_⟩
        by_cases m : i≤(l+r)/2
        · exact u i x m
        exact iff_of_true (mono _ _ (by omega) (by omega) y b) (by omega)
      rename_i b
      obtain ⟨a,c,u⟩ := ih _ (by omega) (l:=(l+r)/2+1) (r:=r) (by omega) top
        (fun i j x y z => mono i j (by omega) y z) rfl
      refine ⟨by omega,c,fun i x y => ?_⟩
      by_cases m : (l+r)/2+1≤i
      · exact u i m y
      exact iff_of_false (fun g => b (mono _ _ x (by omega) (by omega) g)) (by omega)
    refine ⟨h,by omega,fun i x y => ?_⟩
    rw [show i=r by omega]; simp [top]

def Convex (f : Nat → Int) (n : Nat) :=
  ∀ i, i+2≤n → 2*f (i+1)≤f i+f (i+2)

theorem slopes (c : Convex f n) (a : i≤j) (b : j<n) :
    f (i+1)-f i≤f (j+1)-f j := by
  induction j with
  | zero => rw [show i=0 by omega]; omega
  | succ j ih =>
    by_cases h : i=j+1
    · rw [h]; omega
    have := ih (by omega) (by omega)
    have := c j (by omega)
    change f (i+1)-f i≤f (j+2)-f (j+1)
    omega

def turn (f : Nat → Int) (n : Nat) :=
  first (fun i => decide (i=n) || decide (f i≤f (i+1))) 0 n

theorem pivot (c : Convex f n) :
    turn f n≤n ∧ (∀ i j, i≤j → j≤turn f n → f j≤f i) ∧
      (∀ i j, turn f n≤i → i≤j → j≤n → f i≤f j) := by
  let p (i : Nat) := decide (i=n) || decide (f i≤f (i+1))
  have m (i j) (_ : 0≤i) (a : i≤j) (b : j≤n) (h : p i=true) : p j=true := by
    simp [p] at h ⊢
    by_cases q : j=n
    · exact .inl q
    have := slopes c a (by omega)
    omega
  obtain ⟨_,r,s⟩ := firstSpec (Nat.zero_le n) (by simp [p]) m
  change first p 0 n≤n ∧ (∀ i j, i≤j → j≤first p 0 n → f j≤f i) ∧
    (∀ i j, first p 0 n≤i → i≤j → j≤n → f i≤f j)
  refine ⟨r,?_,?_⟩
  · intro i j a b
    induction j with
    | zero => rw [show i=0 by omega]; omega
    | succ j ih =>
      by_cases u : i=j+1
      · rw [u]; omega
      have := ih (by omega) (by omega)
      have sp := s j (by omega) (by omega)
      change ((decide (j=n) || decide (f j≤f (j+1)))=true ↔ first p 0 n≤j) at sp
      simp only [Bool.or_eq_true,decide_eq_true_eq] at sp
      omega
  intro i j a b h
  induction j with
  | zero => rw [show i=0 by omega]; omega
  | succ j ih =>
    by_cases u : i=j+1
    · rw [u]; omega
    have := ih (by omega) (by omega)
    have sp := s j (by omega) (by omega)
    change ((decide (j=n) || decide (f j≤f (j+1)))=true ↔ first p 0 n≤j) at sp
    simp only [Bool.or_eq_true,decide_eq_true_eq] at sp
    omega


/-- Return the closed sublevel interval or an empty interval. The
right boundary uses a reversed index to reuse the same binary search. -/
def cut (f : Nat → Int) (n : Nat) (t : Int) :=
  let m := turn f n
  if t<f m then (n+1,n)
  else (first (fun i => decide (f i≤t)) 0 m,
        n-first (fun i => decide (f (n-i)≤t)) 0 (n-m))

theorem inside (c : Convex f n) (h : i≤n) (t : Int) :
    f i≤t ↔ (cut f n t).1≤i ∧ i≤(cut f n t).2 := by
  obtain ⟨b,l,r⟩ := pivot c
  unfold cut
  dsimp only
  split
  · have a : f (turn f n)≤f i := by
      by_cases q : i≤turn f n
      · exact l _ _ q (by omega)
      exact r _ _ (by omega) (by omega) h
    simp only
    omega
  rename_i hi
  obtain ⟨_,w,u⟩ := firstSpec (p:=fun i => decide (f i≤t)) (Nat.zero_le (turn f n))
    (by simp; omega) (by
      intro a d _ z g
      have := l _ _ z g
      simp; omega)
  obtain ⟨_,z,v⟩ := firstSpec (p:=fun i => decide (f (n-i)≤t)) (Nat.zero_le (n-turn f n))
    (by dsimp only; rw [Nat.sub_sub_self b]; simp; omega) (by
      intro a d _ s q
      have := r (n-d) (n-a) (by omega) (by omega) (by omega)
      simp; omega)
  dsimp only
  by_cases p : i≤turn f n
  · have := u i (by omega) p
    simp only [decide_eq_true_eq] at this
    omega
  have := v (n-i) (by omega) (by omega)
  rw [Nat.sub_sub_self h,decide_eq_true_eq] at this
  omega

def linear (v : Nat → Int) (n : Nat) :=
  ∀ i, i+2≤n → 2*v (i+1)=v i+v (i+2)

theorem cell {x y z : Nat → Int} {q r : Int}
    (Q : 0≤q) (R : 0≤r) (X : linear x n) (Y : linear y n) (Z : linear z n) :
    Convex (fun i => score q r (x i) (y i) (z i)) n := by
  intro i h
  have w := convexScore (a:=1) (b:=1) (c:=x (i+1)) (x:=y (i+1)) (f:=z (i+1))
    (u:=x i) (v:=x (i+2)) (y:=y i) (z:=y (i+2)) (g:=z i) (h:=z (i+2))
    (by decide) (by decide) (by decide) Q R (by have := X i h; omega)
    (by have := Y i h; omega) (by have := Z i h; omega)
  dsimp only
  omega

theorem report {x y z : Nat → Int} {q r : Int}
    (Q : 0≤q) (R : 0≤r) (X : linear x n) (Y : linear y n) (Z : linear z n)
    (h : i≤n) (t : Int) :
    let pair := cut (fun i => score q r (x i) (y i) (z i)) n t
    t<score q r (x i) (y i) (z i) ↔ i<pair.1 ∨ pair.2<i := by
  have w := inside (cell Q R X Y Z) h t
  dsimp only at *
  omega

#print axioms firstSpec
#print axioms pivot
#print axioms inside
#print axioms report

end CellSearch
