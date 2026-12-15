import BoundaryThree
namespace WordSum
open UniqueSum UniqueSum.Group
open Slope (mul mul_add delta delta_eq delta_spec cancelR imageLower imageExhaust shortCover)
open RegisterLower (rightZero cancel)
variable {G : Type} [Group G]
variable {A B C : G → Prop} {a b : Row G} {l r t : List (Row G)}
  {d e : G} {i j n m k L J : Nat}
namespace Mixed
variable {X Y D U : G → Prop} {x y z : G} {p q w : List G} {u v : Nat}

theorem EdgeCase.letter (g : EdgeCase (x::p) l) :
    period (joint (x::p) l) x := by
  apply Classical.byContradiction
  intro no
  by_cases s : card (joint (x::p) l)≤card (joint p l)+1
  · obtain ⟨h,v⟩ := repeatStep g.ok s no
    apply g.bad
    apply trim _ v
    apply inverse h
    have := g.tight
    simp only [price,List.length_cons] at this ⊢
    omega
  have u := ceiling p l
  have t := g.tight
  rw [show price (x::p) l=price p l+2 by simp only [price,List.length_cons]; omega] at t
  have r := (goodFree.mp g.ok).2.1
  have bad : ¬Lift p l := fun h => g.bad (extendLetter g.ok h (by omega))
  have lim : ¬card (joint p l)+2≤price p l := fun v => bad (inverse r v)
  have edge : EdgeCase p l := ⟨r,g.many,by omega,bad⟩
  have := edge.periods
  have := stepCost g.ok
  omega

theorem EdgeCase.free (g : EdgeCase p l) :
    ∀ y, sums p y → period (joint p l) y := by
  have letters (x) (h : x∈p) : period (joint p l) x := by
    obtain ⟨u,v,rfl⟩ := List.append_of_mem h
    have e : (u++x::v).Perm (x::(u++v)) := List.perm_middle
    have t := permSums e
    have z : joint (u++x::v) l=joint (x::(u++v)) l := by unfold joint; rw [t.1]
    rw [z]
    apply EdgeCase.letter
    refine ⟨⟨t.2.2.mp g.ok.1,g.ok.2.1,by rw [←t.1]; exact g.ok.2.2⟩,g.many,?_,?_⟩
    · rw [←z,g.tight,price,price,e.length_eq]
    rintro ⟨d,n,m,c,b,f,s⟩
    exact g.bad ⟨d,n,m,c.perm e.symm,b,f,z.trans s⟩
  suffices ∀ (H : G → Prop), Sub H → ∀ q : List G, (∀ x∈q, H x) → ∀ y, sums q y → H y from
    this _ (perSub _) _ letters
  intro H s q
  induction q with
  | nil => rintro _ y (e : y=0); rw [e]; exact s.zero
  | cons y q ih =>
    rintro all _ ⟨u,v,b,c,rfl⟩
    apply s.add _ (ih (fun x h => all x (by simp [h])) _ c)
    rcases eitherStep b with rfl|rfl
    · exact s.zero
    exact all _ (by simp)

theorem EdgeCase.protrude (g : EdgeCase p l) (no : ¬Sub (joint p l)) :
    ∃ a r d x, l.Perm (a::r) ∧ Triangle a (period (joint p l)) d x := by
  by_cases b : ∀ a∈l, ∀ y, a.set y → period (joint p l) y
  · have all : ∀ y, reach l y → period (joint p l) y := by
      suffices ∀ (H : G → Prop), Sub H → ∀ r : List (Row G),
          (∀ a∈r, ∀ y, a.set y → H y) → ∀ y, reach r y → H y from this _ (perSub _) l b
      intro H s r
      induction r with
      | nil => rintro _ y (e : y=0); rw [e]; exact s.zero
      | cons a r ih =>
        rintro h _ ⟨u,v,c,t,rfl⟩
        exact s.add (h a (by simp) _ c) (ih (fun x q => h x (by simp [q])) _ t)
    have eq : joint p l=period (joint p l) := by
      funext y; apply propext; constructor
      · rintro ⟨u,v,c,t,rfl⟩; exact (perSub _).add (all _ c) (g.free _ t)
      intro h; simpa only [zero_add] using (h 0).mp (first _ _)
    exact (no (eq.symm ▸ perSub _)).elim
  obtain ⟨a,h,t⟩ : ∃ a∈l, ¬∀ y, a.set y → period (joint p l) y := by
    apply Classical.byContradiction; intro w
    exact b (fun a h => Classical.byContradiction fun t => w ⟨_,h,t⟩)
  obtain ⟨u,v,rfl⟩ := List.append_of_mem h
  have z : (u++a::v).Perm (a::(u++v)) := List.perm_middle
  rw [jointPerm _ z] at t ⊢
  obtain ⟨d,x,w⟩ := (g.perm z).row.resolve_left t
  exact ⟨a,_,d,x,z,w⟩

theorem EdgeCase.tiny (g : EdgeCase p (a::l)) (u : card (period (joint p (a::l)))=3) :
    ∃ d x, Triangle a (period (joint p (a::l))) d x := by
  apply g.row.resolve_left
  intro h
  have := mono h
  have := rowSize a
  have := a.long
  omega
#print axioms EdgeCase.free
#print axioms EdgeCase.protrude


variable {P : G → Prop}

theorem Triangle.has (h : Triangle a P d x) : a.set d :=
  (h.shape _).mpr (.inr (.inl rfl))

theorem Triangle.double (h : Triangle a P d x) (s : Sub P) : d+d= -d := by
  rcases h.all _ (s.add h.inside h.inside) with q|q|q
  · exact (h.ne (negEq q)).elim
  · exact (h.nz (cancel _ _ _ (q.trans (rightZero _).symm))).elim
  exact q

theorem Triangle.align (h : Triangle a P d x) (t : Triangle b P e y)
    (u : apart a.set b.set) : e=d := by
  rcases h.all _ t.inside with z|z|z
  · exact (t.nz z).elim
  · exact z
  exact (h.nz (u _ _ h.has t.has (by rw [z,rn])).1).elim

theorem EdgeCase.two (g : EdgeCase p (a::b::l)) (h : Triangle a (period (joint p (a::b::l))) d x) :
    p=[] ∧ l=[] ∧ ∃ y, Triangle b (period (joint p (a::b::l))) d y := by
  let P := period (joint p (a::b::l))
  have s : Sub P := perSub _
  have sw : (a::b::l).Perm (b::a::l) := List.Perm.swap b a l
  have q := (g.perm sw).tiny (by rw [←jointPerm p sw,h.size])
  rw [←jointPerm p sw] at q
  obtain ⟨e,y,t⟩ := q
  obtain ⟨r,u⟩ := goodCons.mp g.ok
  rw [cons] at u
  have ap := u.sub (subLeft _ (first p l))
  have eq := h.align t ap
  subst e
  have none (v) (hv : joint p l v) (pv : P v) : v=0 := by
    rcases h.all _ pv with z|rfl|rfl
    · exact z
    · exact (h.nz (u _ _ h.has ⟨_,_,t.has,hv,rfl⟩
        (by rw [h.double s,rn])).1).elim
    exact (h.nz (u _ _ h.has (subRight (base _) _ _ hv) (rn _)).1).elim
  refine ⟨?_,?_,y,t⟩
  · cases p with
    | nil => rfl
    | cons z p =>
      have v := takes (show z∈z::p by simp)
      exact (unit g.ok.1.1 (by omega) (none _ (subRight (member _) _ _ v) (g.free _ v))).elim
  cases l with
  | nil => rfl
  | cons c l =>
    have perm : (a::b::c::l).Perm (c::a::b::l) :=
      (List.Perm.cons a (List.Perm.swap c b l)).trans (List.Perm.swap c a _)
    have m := (g.perm perm).tiny (by rw [←jointPerm _ perm,h.size])
    rw [←jointPerm _ perm] at m
    obtain ⟨w,z,m⟩ := m
    have inc : joint p (c::l) w := by
      rw [cons]; exact subLeft _ (first _ _) _ m.has
    exact (m.nz (none _ inc m.inside)).elim
#print axioms EdgeCase.two

end Mixed
end WordSum
