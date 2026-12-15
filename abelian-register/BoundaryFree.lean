import AllLengths
namespace WordSum
open UniqueSum UniqueSum.Group
open Slope (mul mul_add delta delta_eq delta_spec cancelR imageLower imageExhaust shortCover)
open RegisterLower (rightZero cancel)
variable {G : Type} [Group G]
variable {A B C : G → Prop} {a b : Row G} {l r t : List (Row G)}
  {d e : G} {i j n m k L J : Nat}
namespace Mixed
variable {X Y D U : G → Prop} {x y z : G} {p q w : List G} {u v b c : Nat}

theorem freeCons (x : G) (p : List G) (l : List (Row G)) :
    joint (x::p) l=plus (ray x 1) (joint p l) := by
  rw [joint,sums,←assoc,plusSwap (reach l),assoc]; rfl

theorem goodFree : Good (x::p) l ↔ Free x 1 ∧ Good p l ∧ apart (ray x 1) (joint p l) := by
  have m := groupSafe (origin x 1) (bottom p) (member l)
  rw [plusSwap (sums p)] at m
  constructor
  · rintro ⟨⟨f,h,u⟩,s,t⟩
    obtain ⟨v,w⟩ := m.mp ⟨t.symm,u⟩
    exact ⟨f,⟨h,s,w.symm⟩,v⟩
  rintro ⟨f,⟨h,s,w⟩,v⟩
  obtain ⟨t,u⟩ := m.mpr ⟨v,w.symm⟩
  exact ⟨⟨f,h,u⟩,s,t.symm⟩

theorem inheritPeriod (p : Periodic B) : Periodic (plus A B) := by
  obtain ⟨x,n,h⟩ := p
  apply closedPeriod n
  rintro _ ⟨u,v,a,b,rfl⟩
  exact ⟨u,_,a,(h v).mp b,by rw [←add_assoc,add_comm _ x]⟩

theorem eitherStep (h : ray x 1 y) : y=0 ∨ y=x := by
  obtain ⟨i,s,rfl⟩ := h
  rcases Nat.eq_zero_or_pos i with rfl|p
  · exact .inl rfl
  exact .inr (by rw [show i=1 by omega]; exact rightZero _)

/-- One new sum forces the previous translated set to cover every nonzero point. -/
theorem fill (g : Good (x::p) l)
    (sz : card (joint (x::p) l)≤card (joint p l)+1)
    (b : joint (x::p) l y) (nz : y≠0) : joint p l (-x+y) := by
  obtain ⟨f,_,v⟩ := goodFree.mp g
  let D (z : G) := joint p l (-x+z)
  have sub (z) (h : D z ∨ z=0) : joint (x::p) l z := by
    rcases h with h|rfl
    · rw [freeCons]
      exact ⟨x,_,single _,h,by rw [←add_assoc,rn,zero_add]⟩
    exact first _ _
  have nd : ¬D 0 := fun h => unit f (by omega) (v x _ (single _) h
    (by rw [←add_assoc,rn,zero_add])).1
  have lo := inc (B:=fun z => D z ∨ z=0) (fun _ h => .inl h) nd (.inr rfl)
  have c : card D=card (joint p l) := translateCard _ _
  exact (exhaust sub (by omega) _ b).resolve_right nz


theorem rayCover (v : Weights d p n) (w : Letters d l m) (a : joint p l x) :
    ray d (m+n) x := by
  have combine {i j} {A B : G → Prop} (s : ∀ y, A y → ray d i y)
      (t : ∀ y, B y → ray d j y) (z) (g : plus A B z) : ray d (i+j) z := by
    rw [←plusRay]
    obtain ⟨u,b,h,k,rfl⟩ := g
    exact ⟨_,_,s _ h,t _ k,rfl⟩
  apply combine (A:=reach l) (B:=sums p) _ _ x a
  · clear a
    induction w with
    | nil => exact fun y (e : y=0) => e ▸ origin _ _
    | cons c _ ih => exact combine (contained c) ih
  clear a
  induction v with
  | nil => exact fun y (e : y=0) => e ▸ origin _ _
  | @cons k r p y _ e _ ih =>
    refine combine (fun z (b : ray y 1 z) => ?_) ih
    rcases eitherStep b with rfl|rfl
    · exact origin _ _
    exact ⟨k,by omega,e⟩

theorem trim (h : Lift (x::p) l) (s : card (joint (x::p) l)≤card (joint p l)+1) :
    Lift p l := by
  obtain ⟨d,n,m,v,w,f,e⟩ := h
  cases v with
  | @cons k n _ _ pos _ c =>
    have g : Free d (m+n) := fun i h b => f i h (by omega)
    rw [e,raySize f] at s
    have sub := fun y (a : joint p l y) => rayCover c w a
    refine ⟨d,n,m,c,w,g,?_⟩
    funext y; apply propext
    exact ⟨sub y,exhaust sub (by rw [raySize g]; omega) y⟩

theorem repeatStep (g : Good (x::p) l)
    (sz : card (joint (x::p) l)≤card (joint p l)+1)
    (np : ¬period (joint (x::p) l) x) :
    Good (x::x::p) l ∧ card (joint (x::x::p) l)≤card (joint (x::p) l)+1 := by
  obtain ⟨f,_,_⟩ := goodFree.mp g
  have back (y) (h : joint (x::p) l y) (nz : y≠0) : joint (x::p) l (-x+y) := by
    rw [freeCons]
    exact subRight (origin _ _) _ _ (fill g sz h nz)
  have nd : ¬joint (x::p) l (-x) := by
    intro h
    apply np
    suffices period (joint (x::p) l) (-x) from by simpa only [doubleNeg] using (perSub _).neg this
    apply invariant
    intro y a
    rw [add_comm y]
    by_cases b : y=0
    · rwa [b,rightZero]
    exact back _ a b
  have ap : apart (ray x 1) (joint (x::p) l) := by
    intro y z h b e
    rcases eitherStep h with rfl|rfl
    · exact ⟨rfl,by rwa [zero_add] at e⟩
    exact (nd ((negEq ((add_comm _ _).trans e)) ▸ b)).elim
  refine ⟨goodFree.mpr ⟨f,g,ap⟩,?_⟩
  let D (z : G) := joint (x::p) l (-x+z)
  let O (z : G) := z=0
  have sub (z) (a : joint (x::x::p) l z) : D z ∨ O z := by
    rw [freeCons] at a
    obtain ⟨y,w,b,c,rfl⟩ := a
    rcases eitherStep b with rfl|rfl
    · rw [zero_add]
      by_cases eq : w=0
      · exact .inr eq
      exact .inl (back _ c eq)
    left; unfold D; rwa [←add_assoc,neg_add,zero_add]
  have r : card D=card (joint (x::p) l) := translateCard _ _
  have t : card O≤1 := shortCover O [0] (fun _ h => List.mem_singleton.mpr h)
  have := inclExcl D O
  exact Nat.le_trans (mono sub) (by omega)

#print axioms repeatStep
#print axioms trim

end Mixed
end WordSum
