import AxisDichotomy
namespace RegisterLimit
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero cancel)
open Slope (mul mul_add cancelR delta delta_spec delta_eq)
variable {G : Type} [Group G] {S : G → Prop} {u j k : Nat} {g x y : G}
variable {T : G → Prop}

noncomputable def common (T : G → Prop) (x : G) :=
  card (fun y => T y ∧ T (x+y))
noncomputable def loss (T : G → Prop) (x : G) := card T-common T x

theorem commonLe (T : G → Prop) (x : G) : common T x≤card T :=
  mono (fun _ h => h.1)

theorem commonOpp (T : G → Prop) (x : G) : common T (-x)=common T x := by
  unfold common
  rw [←translateCard x (fun y => T y ∧ T (-x+y))]
  congr 1
  funext y; apply propext
  rw [←add_assoc,neg_add,zero_add,and_comm]

theorem commonZero (T : G → Prop) : common T 0=card T := by
  unfold common
  simp only [zero_add,and_self]

theorem lossAdd (T : G → Prop) (x y : G) : loss T (x+y)≤loss T x+loss T y := by
  let U := fun w => T w ∧ T (y+w)
  let V := fun w => T (y+w) ∧ T (x+(y+w))
  have a : card U=common T y := rfl
  have b : card V=common T x := translateCard y (fun w => T w ∧ T (x+w))
  have c := inclExcl U V
  have d : card (fun w => U w ∨ V w) ≤ card T := by
    rw [←translateCard y T]
    exact mono (by rintro w (u|v);exact u.2;exact v.1)
  have e : card (fun w => U w ∧ V w) ≤ common T (x+y) := by
    apply mono
    intro w h
    exact ⟨h.1.1,by rw [add_assoc]; exact h.2.2⟩
  unfold loss; omega

theorem ballLoss {d : Nat} (p : Ball S j x) (l : ∀ x, S x → loss T x≤d) :
    loss T x ≤ j*d := by
  induction p with
  | zero => simp [loss,commonZero]
  | @cons _ x y hx _ ih =>
    have := lossAdd T x y
    have := l x hx
    rw [Nat.succ_mul];omega

noncomputable def weight (P : G → Prop) (f : G → Nat) :=
  ((Group.elems.filter (fun x => @decide (P x) (Classical.propDecidable _))).map f).sum

theorem weightLE (P : G → Prop) (f : G → Nat) (n : Nat) (h : ∀ x, P x → n≤f x) :
    card P*n ≤ weight P f := by
  classical
  unfold card weight
  induction (Group.elems (G:=G)) with
  | nil => simp
  | cons x s ih =>
    by_cases e : P x
    · have := h x e
      simp only [List.filter_cons,decide_eq_true e,ite_true,List.map_cons,List.sum_cons,
        List.length_cons,Nat.succ_mul] at *
      omega
    simp [List.filter_cons,e];exact ih

theorem weightUp (P : G → Prop) (f : G → Nat) (n : Nat) (h : ∀ x, f x≤n) :
    weight P f ≤ card P*n := by
  classical
  unfold card weight
  induction (Group.elems (G:=G)) with
  | nil => simp
  | cons x s ih =>
    by_cases e : P x
    · have := h x
      simp only [List.filter_cons,decide_eq_true e,ite_true,List.map_cons,List.sum_cons,
        List.length_cons,Nat.succ_mul] at *
      omega
    simp [List.filter_cons,e];exact ih

#print axioms ballLoss
theorem flipMatrix {α β : Type} (s : List α) (t : List β) (f : α → β → Nat) :
    (s.map (fun x => (t.map (f x)).sum)).sum =
    (t.map (fun y => (s.map (fun x => f x y)).sum)).sum := by
  induction s with
  | nil => induction t with
    | nil => rfl
    | cons _ _ ih => simp at *;exact ih
  | cons x s ih =>
    rw [List.map_cons,List.sum_cons,ih]
    clear ih
    induction t with
    | nil => simp
    | cons y t j =>
      simp only [List.map_cons,List.sum_cons] at j ⊢
      omega

theorem weightCard (P Q : G → Prop) :
    weight P (fun x => @ite Nat (Q x) (Classical.propDecidable _) 1 0) =
      card (fun x => P x ∧ Q x) := by
  classical
  unfold weight card
  induction (Group.elems (G:=G)) with
  | nil => simp
  | cons x s ih =>
    by_cases p : P x <;> by_cases q : Q x <;>
      simp only [List.filter_cons,decide_eq_true_eq,p,q,true_and,false_and,ite_true,
        ite_false,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢ <;> omega

theorem doubleCount (P T : G → Prop) :
    weight P (common T) ≤ card T * card T := by
  classical
  let f (x y : G) : Nat := if T (x+y) then 1 else 0
  have c : common T = fun x => weight T (f x) := by
    funext x
    exact (weightCard T (fun y => T (x+y))).symm
  rw [c]
  have d : weight P (fun x => weight T (f x)) =
      weight T (fun y => weight P (fun x => f x y)) := flipMatrix _ _ f
  rw [d]
  apply weightUp
  intro y
  have b := weightCard P (fun x => T (x+y))
  unfold f
  rw [b,←translateCard y T]
  exact mono (fun x h => by rw [add_comm]; exact h.2)

theorem nearBall {d : Nat} (a : ∀ x, S x → loss T x≤d) (v : 0<card T)
    (h : 40*u*d<card T) (le : card T≤6*(u*u)) :
    card (Ball S (20*u)) ≤ 12*(u*u) ∧
    ∀ x, Ball S (20*u) x → ∃ y, T y ∧ T (x+y) := by
  have t (x) (p : Ball S (20*u) x) : card T-20*u*d≤common T x := by
    have := ballLoss p a
    unfold loss at this;omega
  have b : 2*(20*u*d)=40*u*d := by rw [←Nat.mul_assoc,←Nat.mul_assoc]
  constructor
  · have w := Nat.le_trans (weightLE _ _ _ t) (doubleCount _ _)
    have y := Nat.mul_le_mul_left (card (Ball S (20*u))) (show card T ≤
      (card T-20*u*d)+(card T-20*u*d) by omega)
    rw [Nat.mul_add] at y
    have z : card (Ball S (20*u))*card T≤(card T+card T)*card T := by
      rw [Nat.add_mul];omega
    have := Nat.le_of_mul_le_mul_right z v;omega
  intro x p
  have := t x p
  apply Classical.byContradiction
  intro no
  have z : common T x=0 := emptySize (fun y e => no ⟨y,e⟩)
  omega

#print axioms nearBall
end RegisterLimit
