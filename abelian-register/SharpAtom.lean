import SharpSets
namespace WordSum
open UniqueSum UniqueSum.Group
open Slope (mul mul_add delta delta_eq delta_spec cancelR imageLower imageExhaust shortCover)
open RegisterLower (rightZero cancel)
variable {G : Type} [Group G]
variable {A B C : G → Prop} {a b : Row G} {l r t : List (Row G)}
  {d e : G} {i j n m k L J : Nat}
variable {H K P Q X Y U V D : G → Prop} {x y z v w : G}

/-- If the second set is contained in a subgroup, every occupied coset
away from zero contributes at least its original points. -/
theorem restrict (h : Critical A B) (s : Sub K) (u : ∀ y, B y → K y) :
    Critical (fun x => A x ∧ K x) B ∧
    ∀ x, A x → ¬K x → ∀ y, B y → A (x+y) := by
  let T (x : G) := A x ∧ K x
  have sub : ∀ x, T x → A x := fun _ => And.left
  have inside : ∀ z, plus T B z → K z := by
    rintro _ ⟨x,y,h,g,rfl⟩; exact s.add h.2 (u _ g)
  obtain ⟨a,b,ok,c⟩ := h
  have tz : T 0 := ⟨a,s.zero⟩
  have t : apart T B := (ok.symm.sub sub).symm
  have p := minusSize sub
  have q := minusSize (plusMono sub B)
  have sub' : ∀ x, A x ∧ ¬T x → plus A B x ∧ ¬plus T B x :=
    fun x g => ⟨subLeft A b _ g.1,fun v => g.2 ⟨g.1,inside x v⟩⟩
  have r := mono sub'
  have := scherk _ _ tz b t
  refine ⟨⟨tz,b,t,by change card T+_=card (plus T B)+_; omega⟩,?_⟩
  intro x hx out y hy
  have no : ¬plus T B (x+y) := fun v => out ((s.move (u _ hy)).mp (inside _ v))
  exact (exhaust sub' (by omega) _ ⟨⟨_,_,hx,hy,rfl⟩,no⟩).1

structure Atom (X B : G → Prop) : Prop where
  big : Big X
  crit : Critical X B
  least : ∀ Y, (∀ x, Y x → X x) → Critical Y B → Big Y → ∀ x, X x → Y x

theorem atomExists (h : Critical A B) (big : Big A) :
    ∃ X, (∀ x, X x → A x) ∧ Atom X B := by
  generalize e : card A=n
  induction n using Nat.strongRecOn generalizing A with
  | ind n ih =>
    by_cases m : Atom A B
    · exact ⟨A,fun _ => id,m⟩
    have r : ∃ Y, (∀ x, Y x → A x) ∧ Critical Y B ∧ Big Y ∧ card Y<n := by
      apply Classical.byContradiction
      intro no
      apply m
      refine ⟨big,h,?_⟩
      intro Y sub g b
      exact exhaust sub (by
        apply Nat.le_of_not_lt; intro z; exact no ⟨Y,sub,g,b,by omega⟩)
    obtain ⟨Y,sub,g,b,p⟩ := r
    obtain ⟨X,t,u⟩ := ih _ p g b rfl
    exact ⟨X,fun x q => sub _ (t x q),u⟩

def punct (X : G → Prop) (x : G) := X x ∧ x≠0
def extra (X B : G → Prop) (x : G) := plus X B x ∧ ¬B x
def vacant (X B : G → Prop) (x : G) := ¬punct (plus X B) x

/-- A cut opposite a vacant point preserves criticality. -/
theorem cut (h : Critical X B) (hv : vacant X B v) :
    Critical (fun x => X x ∧ vacant X B (v+ -x)) B := by
  obtain ⟨a,b,ok,c⟩ := h
  let Y (x : G) := X x ∧ vacant X B (v+ -x)
  have sub : ∀ x, Y x → X x := fun _ => And.left
  have yz : Y 0 := ⟨a,by rwa [show -(0:G)=0 from
    (rightZero _).symm.trans (neg_add _),rightZero]⟩
  have ap := (ok.symm.sub sub).symm
  have p := minusSize sub
  have q := minusSize (plusMono sub B)
  have lost (z) (hz : X z ∧ ¬Y z) :
      plus X B (v+ -z) ∧ ¬plus Y B (v+ -z) := by
    have u : punct (plus X B) (v+ -z) := Classical.byContradiction (fun no => hz.2 ⟨hz.1,no⟩)
    refine ⟨u.1,?_⟩
    rintro ⟨x,y,hx,hy,e⟩
    have eq : v+ -x=z+y := by
      apply cancelR _ _ x
      rw [shiftFwd,add_assoc,add_comm y, e,add_comm z,shiftFwd]
    apply hx.2
    rw [eq]
    refine ⟨⟨_,_,hz.1,hy,rfl⟩,?_⟩
    intro bad
    have z0 := (ok _ _ hz.1 hy bad).1
    exact hz.2 (z0.symm ▸ yz)
  have r := mono (B:=fun z => plus X B (v+ -z) ∧ ¬plus Y B (v+ -z)) lost
  rw [shiftReflect v (fun z => plus X B z ∧ ¬plus Y B z)] at r
  have := scherk _ _ yz b ap
  exact ⟨yz,b,ap,by change card Y+_=card (plus Y B)+_; omega⟩

theorem dichotomy (h : Atom X B) (hv : vacant X B v) :
    (∀ x, punct X x → vacant X B (v+ -x)) ∨
    (∀ x, punct X x ↔ extra X B (v+ -x)) := by
  let Y (x : G) := X x ∧ vacant X B (v+ -x)
  by_cases g : Big Y
  · have r := h.least Y (fun _ => And.left) (cut h.crit hv) g
    exact .inl (fun _ p => (r _ p.1).2)
  right
  have sub : ∀ x, punct X x → extra X B (v+ -x) := by
    intro x hx
    have t : punct (plus X B) (v+ -x) :=
      Classical.byContradiction (fun bad => g ⟨_,⟨hx.1,bad⟩,hx.2⟩)
    refine ⟨t.1,?_⟩
    intro b
    have e : x+(v+ -x)=v := by rw [add_comm x,shiftFwd]
    exact hv ⟨⟨_,_,hx.1,b,e⟩,fun z => hx.2 (h.crit.2.2.1 _ _ hx.1 b (e.trans z)).1⟩
  have e := minusSize (subRight h.crit.1 B)
  have co := minusSize (A:=fun x => x=0) (B:=X) (by rintro _ rfl; exact h.crit.1)
  have u := singleton (A:=fun x : G => x=0) rfl (by rintro ⟨x,rfl,no⟩; contradiction)
  change card (fun x : G => x=0)+card (punct X)=card X at co
  have sz : card (fun x => extra X B (v+ -x))≤card (punct X) := by
    rw [shiftReflect]
    have := h.crit.2.2.2
    unfold extra
    omega
  exact fun x => ⟨sub _,exhaust sub sz x⟩

#print axioms dichotomy

end WordSum
