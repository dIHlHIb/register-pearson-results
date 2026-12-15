import SharpGrid
namespace WordSum
open UniqueSum UniqueSum.Group
open Slope (mul mul_add delta delta_eq delta_spec cancelR imageLower imageExhaust shortCover)
open RegisterLower (rightZero cancel)
variable {G : Type} [Group G]
variable {A B C : G → Prop} {a b : Row G} {l r t : List (Row G)}
  {d e : G} {i j n m k L J : Nat}

def ray (d : G) (L : Nat) (x : G) := ∃ i, i≤L ∧ x=mul d i
def Free (d : G) (L : Nat) := ∀ i, 0<i → i≤L → mul d i≠0
def Directed (A : G → Prop) := ∃ d L, Free d L ∧ A=ray d L

theorem origin (d : G) (L : Nat) : ray d L 0 := ⟨0,Nat.zero_le _,rfl⟩

theorem mulRight (d : G) (i : Nat) : mul d (i+1)=mul d i+d :=
  add_comm d (mul d i)

theorem mulTimes (d : G) (k i : Nat) : mul (mul d k) i=mul d (i*k) := by
  induction i with
  | zero => simp [mul]
  | succ i ih => rw [mulRight,ih,Nat.succ_mul,mul_add]

def path (f : Free d L) : Walk (ray d L) L where
  p := mul d
  start := rfl
  step i j h u := ⟨_,⟨j-i,by omega,rfl⟩,f _ (by omega) (by omega),
    by rw [←mul_add,Nat.sub_add_cancel (by omega)]⟩

theorem raySize (f : Free d L) : card (ray d L)=L+1 := by
  apply Nat.le_antisymm
  · have u := shortCover (ray d L) ((List.range (L+1)).map (mul d)) (by
      rintro _ ⟨i,h,rfl⟩
      exact List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩)
    simpa using u
  apply Nat.le_trans (imageLower (mul d) (L+1) (fun i j h g => (path f).diff h (by omega)))
  exact mono (by rintro _ ⟨i,h,rfl⟩; exact ⟨i,by omega,rfl⟩)

theorem Free.inj (f : Free d L) (hi : i≤L) (hj : j≤L)
    (eq : mul d i=mul d j) : i=j :=
  (path f).index 0 hi hj (by change mul d i+0=mul d j+0; rw [eq])

theorem plusSwap (A B : G → Prop) : plus A B=plus B A := by
  funext x; apply propext; constructor <;>
    rintro ⟨u,v,h,g,rfl⟩ <;> exact ⟨_,_,g,h,add_comm _ _⟩

theorem strips (f : Free d L) (g : Free e J) (ok : apart (ray d L) (ray e J))
    (hl : 1≤L) (hj : 1≤J) (a : ¬ray d L e) (b : ¬ray e J d) :
    2*(L+J)≤card (plus (ray d L) (ray e J)) := by
  apply (path f).strips (path g) (origin _ _) (origin _ _) ok hl hj
  · intro i _
    change ¬ray e J (delta (mul d (i+1)) (mul d i))
    rwa [(delta_eq (mul d (i+1)) (mul d i) d).mpr rfl]
  intro i _
  change ¬ray d L (delta (mul e (i+1)) (mul e i))
  rwa [(delta_eq (mul e (i+1)) (mul e i) e).mpr rfl]

def Coords (a : Row G) (d : G) (w : Nat) :=
  ∃ c : Nat → Nat, c 0=0 ∧ c a.n=w ∧
    (∀ i j, i<j → j≤a.n → c i<c j) ∧ ∀ i, i≤a.n → a.p i=mul d (c i)

inductive Letters (d : G) : List (Row G) → Nat → Prop where
  | nil : Letters d [] 0
  | cons {a : Row G} {n m : Nat} {l : List (Row G)} : Coords a d n → Letters d l m → Letters d (a::l) (n+m)

def Straight (l : List (Row G)) :=
  ∃ d L, Letters d l L ∧ Free d L ∧ reach l=ray d L

theorem lettersApp (h : Letters d l L) (g : Letters d r J) :
    Letters d (l++r) (L+J) := by
  induction h with
  | nil => simpa
  | cons a _ ih =>
    rw [List.cons_append,Nat.add_assoc]
    exact .cons a ih

theorem lettersPerm (p : l.Perm r) (h : Letters d l L) : Letters d r L := by
  induction p generalizing L with
  | nil => exact h
  | cons _ _ ih => cases h with | cons a b => exact .cons a (ih b)
  | swap a b l =>
    cases h with
    | cons b s =>
      cases s with
      | cons a t =>
        rw [Nat.add_left_comm]
        exact .cons a (.cons b t)
  | trans _ _ ih ik => exact ik (ih h)

theorem straightPerm (p : l.Perm r) (h : Straight l) : Straight r := by
  obtain ⟨d,L,u,f,e⟩ := h
  exact ⟨d,L,lettersPerm p u,f,(reachPerm p).symm.trans e⟩

theorem scale (h : Letters (mul d k) l L) (pos : 0<k) : Letters d l (L*k) := by
  induction h with
  | nil => rw [Nat.zero_mul]; exact .nil
  | cons a _ ih =>
    rw [Nat.add_mul]
    refine .cons ?_ ih
    obtain ⟨c,z,t,s,p⟩ := a
    exact ⟨fun i => c i*k,by simp [z],by simp [t],
      fun i j ij u => Nat.mul_lt_mul_of_pos_right (s i j ij u) pos,
      fun i u => (p i u).trans (mulTimes _ _ _)⟩

end WordSum
