import SharpPair
namespace WordSum
open UniqueSum UniqueSum.Group
open Slope (mul mul_add delta delta_eq delta_spec cancelR imageLower imageExhaust shortCover)
open RegisterLower (rightZero cancel)
variable {G : Type} [Group G]
variable {A B C : G → Prop} {a b : Row G} {l r t : List (Row G)}
  {d e : G} {i j n m k L J : Nat}
variable {H K P Q X Y U V D : G → Prop} {x y z v w : G}

@[simp] theorem rn (x : G) : x+ -x=0 := by rw [add_comm,neg_add]
@[simp] theorem shiftBack (x y : G) : x+y+ -y=x := by rw [add_assoc,rn,rightZero]
@[simp] theorem shiftFwd (x y : G) : x+ -y+y=x := by rw [add_assoc,neg_add,rightZero]
@[simp] theorem doubleNeg (x : G) : - -x=x := cancelR _ _ (-x) (by rw [neg_add,rn])
theorem negSwap (x y : G) : -(x+y)= -y+ -x := by
  apply cancelR _ _ (x+y)
  rw [neg_add,←add_assoc _ x,shiftFwd,neg_add]
theorem negEq (h : x+y=0) : x= -y := cancelR _ _ y (h.trans (neg_add _).symm)
theorem negNe (h : x≠0) : -x≠0 := by
  intro e; have t := neg_add x; rw [e,zero_add] at t; contradiction

theorem exhaust (sub : ∀ x, A x → B x) (size : card B≤card A) : ∀ x, B x → A x := by
  intro x hx
  exact Classical.byContradiction (fun no => by have := inc sub no hx; omega)

theorem invariant (h : ∀ x, A x → A (x+d)) : ∀ x, A x ↔ A (x+d) := by
  have s : ∀ x, A x → A (d+x) := fun x a => by rw [add_comm]; exact h x a
  intro x
  rw [add_comm]
  exact ⟨s _,exhaust (B:=fun x => A (d+x)) s (Nat.le_of_eq (translateCard d A)) _⟩

theorem pieces (p q : G → Prop) :
    card (fun x => p x ∧ q x)+card (fun x => p x ∧ ¬q x)=card p := by
  have e := inclExcl (fun x => p x ∧ q x) (fun x => p x ∧ ¬q x)
  have union : (fun x => (p x ∧ q x) ∨ p x ∧ ¬q x)=p := by
    funext x; apply propext; exact ⟨fun a => a.elim And.left And.left,
      fun h => (Classical.em (q x)).elim (fun b => .inl ⟨h,b⟩) (fun b => .inr ⟨h,b⟩)⟩
  have empty : (fun x => (p x ∧ q x) ∧ p x ∧ ¬q x)=(fun _ : G => False) := by
    funext x; apply propext; exact ⟨fun b => b.2.2 b.1.2,False.elim⟩
  rw [union,empty] at e
  have z : card (fun _ : G => False)≤0 := shortCover _ [] (fun _ h => h.elim)
  omega

theorem minusSize (sub : ∀ x, A x → B x) :
    card A+card (fun x => B x ∧ ¬A x)=card B := by
  have p := pieces B A
  rwa [show (fun x => B x ∧ A x)=A from
    funext fun _ => propext ⟨And.right,fun h => ⟨sub _ h,h⟩⟩] at p

theorem subLeft (A : G → Prop) (bz : B 0) : ∀ x, A x → plus A B x :=
  fun _ h => ⟨_,_,h,bz,rightZero _⟩
theorem subRight (az : A 0) (B : G → Prop) : ∀ x, B x → plus A B x :=
  fun _ h => ⟨_,_,az,h,zero_add _⟩

structure Sub (H : G → Prop) : Prop where
  zero : H 0
  add : ∀ {x y}, H x → H y → H (x+y)
  neg : ∀ {x}, H x → H (-x)

theorem Sub.move (s : Sub H) (h : H y) : H (x+y) ↔ H x := by
  refine ⟨fun g => ?_,fun g => s.add g h⟩
  simpa only [shiftBack] using s.add g (s.neg h)

def period (A : G → Prop) (x : G) := ∀ u, A u ↔ A (u+x)

theorem perSub (A : G → Prop) : Sub (period A) where
  zero u := by rw [rightZero]
  add := by
    intro x y hx hy u
    rw [←add_assoc]; exact (hx _).trans (hy _)
  neg := by
    intro x hx u
    have := hx (u+ -x)
    rwa [shiftFwd,iff_comm] at this

def spanOf (P : G → Prop) (x : G) := ∀ H : G → Prop, Sub H → (∀ y, P y → H y) → H x
theorem gen (h : P x) : spanOf P x := fun _ _ s => s _ h

theorem spanSub (P : G → Prop) : Sub (spanOf P) where
  zero _ s _ := s.zero
  add := fun h g K s u => s.add (h K s u) (g K s u)
  neg := fun h K s u => s.neg (h K s u)

def OutFull (A H : G → Prop) :=
  ∀ x, A x → ¬H x → ∀ y, H y → A (x+y)

def Big (P : G → Prop) := ∃ x, P x ∧ x≠0

def Critical (A B : G → Prop) :=
  A 0 ∧ B 0 ∧ apart A B ∧ card A+card B=card (plus A B)+1

theorem singleton (h : A 0) (s : ¬Big A) : card A=1 := by
  have low := positive h
  have high := shortCover A [0] (fun x hx => by
    have z : x=0 := Classical.byContradiction (fun ne => s ⟨x,hx,ne⟩)
    simp [z])
  simp only [List.length_cons,List.length_nil] at high
  omega


theorem ontoSize (f : G → G) (s : ∀ y, B y → ∃ x, A x ∧ f x=y) :
    card B≤card A := by
  classical
  let t := Group.elems.filter fun x => decide (A x)
  have q := shortCover B (t.map f) (by
    intro y h
    obtain ⟨x,hx,e⟩ := s _ h
    exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨complete _,decide_eq_true hx⟩,e⟩)
  rw [List.length_map] at q
  exact q

theorem reflect (v x : G) : v+ -(v+ -x)=x := by
  rw [negSwap,doubleNeg,←add_assoc,add_comm v,shiftBack]

theorem shiftReflect (v : G) (P : G → Prop) :
    card (fun x => P (v+ -x))=card P := by
  apply Nat.le_antisymm
  · exact ontoSize (fun x => v+ -x) (fun x h => ⟨_,h,reflect _ _⟩)
  exact ontoSize (fun x => v+ -x) (fun x h => ⟨v+ -x,by simpa only [reflect],reflect _ _⟩)

theorem plusMono (s : ∀ x, A x → X x) (B : G → Prop) :
    ∀ x, plus A B x → plus X B x := by
  rintro _ ⟨x,y,h,g,rfl⟩; exact ⟨_,_,s x h,g,rfl⟩

end WordSum
