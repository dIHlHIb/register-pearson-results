import PhaseCapacity
import SlopeUpper

/-! A scalar row may have disordered internal cells. Its endpoint codes
    delimit a filled interval. No regularity of the decoder is assumed. -/
namespace IntervalRows
open Counting
abbrev Row := Nat → Nat
def Filled (n : Nat) (f : Row) :=
  f 0 = 0 ∧ (∀ x, x≤n → f x ≤ f n) ∧ ∀ j, j≤f n → ∃ x, x≤n ∧ f x=j

def width (n : Nat) (l : List Row) := (l.map (fun f => f n)).sum

inductive Pick (n : Nat) : List Row → Nat → Nat → Prop
  | nil : Pick n [] 0 0
  | cons {f : Row} {l : List Row} {x u a : Nat} (hx : x≤n)
     (rest : Pick n l u a) : Pick n (f::l) (x+u) (f x+a)

variable {n t s h k a b u v : Nat} {l r : List Row} {f : Row}

theorem concat (p : Pick n l u a) (q : Pick n r v b) :
    Pick n (l++r) (u+v) (a+b) := by
  induction p with
  | nil => simpa
  | cons hx _ ih => simpa only [List.cons_append,Nat.add_assoc] using Pick.cons hx ih

theorem reorder (perm : l.Perm r) (p : Pick n l u a) : Pick n r u a := by
  induction perm generalizing u a with
  | nil => exact p
  | cons f _ ih =>
    cases p with
    | cons hx q => exact .cons hx (ih q)
  | swap f g l =>
    cases p with
    | @cons _ _ x _ _ hx q =>
      cases q with
      | @cons _ _ y _ _ hy w =>
        rw [Nat.add_left_comm x y,Nat.add_left_comm (g x) (f y)]
        exact .cons hy (.cons hx w)
  | trans _ _ ih jh => exact jh (ih p)

theorem wide (n : Nat) (perm : l.Perm r) : width n l=width n r :=
  by
    induction perm with
    | nil => rfl
    | cons f _ ih => simp only [width,List.map_cons,List.sum_cons] at *; omega
    | swap => simp only [width,List.map_cons,List.sum_cons]; omega
    | trans _ _ ih jh => exact ih.trans jh

theorem catWidth (n : Nat) (l r : List Row) : width n (l++r)=width n l+width n r := by
  simp [width,Slope.sumCat]

theorem top (n : Nat) (l : List Row) : Pick n l (n*l.length) (width n l) := by
  induction l with
  | nil => simpa [width] using (Pick.nil (n:=n))
  | cons f l ih =>
    simp only [List.length_cons,Nat.mul_succ,Nat.add_comm (n*l.length) n]
    exact .cons (Nat.le_refl _) ih

theorem bottom (all : ∀ f∈l, Filled n f) : Pick n l 0 0 := by
  induction l with
  | nil => exact .nil
  | cons f l ih =>
    have p := Pick.cons (f:=f) (Nat.zero_le n) (ih (fun f hf => all f (by simp [hf])))
    simpa only [Nat.zero_add,(all f (by simp)).1] using p

theorem reach (all : ∀ f∈l, Filled n f) (le : k≤width n l) :
    ∃ u, u≤n*l.length ∧ Pick n l u k := by
  induction l generalizing k with
  | nil =>
    simp only [width,List.map_nil,List.sum_nil] at le
    obtain rfl := Nat.eq_zero_of_le_zero le
    exact ⟨0,Nat.zero_le _,.nil⟩
  | cons f l ih =>
    change k≤f n+width n l at le
    obtain ⟨x,hx,e⟩ := (all f (by simp)).2.2 (min k (f n)) (Nat.min_le_right _ _)
    obtain ⟨u,hu,p⟩ := ih (fun f hf => all f (by simp [hf])) (k:=k-min k (f n)) (by omega)
    have path := Pick.cons (f:=f) hx p
    rw [e,Nat.add_sub_of_le (Nat.min_le_left _ _)] at path
    exact ⟨_,by rw [List.length_cons,Nat.mul_succ]; omega,path⟩

/-- Either two successive levels occur out of order, or the table is
    monotone and a unit change occurs between neighbours. -/
theorem back (all : Filled n f) (pos : 0<f n) :
    ∃ x y, x≤n ∧ y≤n ∧ f x+1=f y ∧ y≤x+1 := by
  apply Classical.byContradiction
  intro no
  have order (x y : Nat) (hx : x≤n) (hy : y≤n) (lt : f x<f y) : x+1<y := by
    induction e : f y generalizing y with
    | zero => omega
    | succ j ih =>
      by_cases eq : f x=j
      · exact Nat.lt_of_not_ge (fun le => no ⟨_,_,hx,hy,by omega,le⟩)
      obtain ⟨z,hz,ez⟩ := all.2.2 j (by have := all.2.1 y hy; omega)
      have := ih z hz (by omega) ez
      have : z+1<y := Nat.lt_of_not_ge (fun le => no ⟨_,_,hz,hy,by omega,le⟩)
      omega
  obtain ⟨i,hi,least⟩ := RegisterLower.least (fun j => 0<f j) n pos
  have bound := least n pos
  have low : i≠0 := by intro z; rw [z,all.1] at hi; omega
  have gap := order (i-1) i (by omega) bound (by
    by_cases gt : 0<f (i-1)
    · have := least _ gt; omega
    omega)
  omega

theorem neutral (all : Filled n f) :
    ∃ x y, x≤n ∧ y≤n ∧ f x=f y ∧ y+n/(f n+1)≤x := by
  let m := n/(f n+1)
  by_cases z : m=0
  · exact ⟨0,0,by omega,by omega,rfl,by change 0+m≤0; omega⟩
  have fit (i) (hi : i<f n+2) : i*m≤n := by
    have := Nat.mul_le_mul_right m (show i≤f n+1 by omega)
    exact Nat.le_trans this (Nat.mul_div_le n (f n+1))
  let v : Nat → Fin (f n+1) := fun i =>
    ⟨if h : i<f n+2 then f (i*m) else 0,by
      split
      · exact Nat.lt_succ_of_le (all.2.1 _ (fit _ (by assumption)))
      omega⟩
  letI : NeZero (f n+1) := ⟨by omega⟩
  letI : UniqueSum.Group (Fin (f n+1)) := RegisterBridge.cyclicGroup _
  apply Classical.byContradiction
  intro no
  have inj (i j : Nat) (lt : i<j) (hj : j<f n+2) : v i≠v j := by
    intro e
    have eq := congrArg Fin.val e
    simp only [v,dif_pos hj,dif_pos (show i<f n+2 by omega)] at eq
    have step := Nat.mul_le_mul_right m lt
    rw [Nat.succ_mul] at step
    exact no ⟨_,_,fit j hj,fit i (by omega),eq.symm,step⟩
  have bound := Nat.le_trans (Slope.imageLower v _ inj) (UniqueSum.bound _)
  change f n+2≤ (RegisterBridge.cyclicGroup (f n+1)).elems.length at bound
  rw [RegisterBridge.order] at bound
  omega
#print axioms back
#print axioms neutral
end IntervalRows
