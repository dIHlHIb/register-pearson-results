import BoundaryFibers
namespace WordSum
open UniqueSum UniqueSum.Group
open Slope (mul mul_add delta delta_eq delta_spec cancelR imageLower imageExhaust shortCover)
open RegisterLower (rightZero cancel)
variable {G : Type} [Group G]
variable {A B C : G → Prop} {a b : Row G} {l r t : List (Row G)}
  {d e : G} {i j n m k L J : Nat}
namespace Mixed
variable {X Y D U : G → Prop} {x y z : G} {p q w : List G} {u v b c : Nat}
namespace Single
variable {P H T : G → Prop}

structure Limit (p : List G) (a : Row G) : Prop where
  ok : Good p [a]
  count : card (joint p [a])=a.n+1+2*p.length
  bad : ¬Lift p [a]

theorem Limit.small (h : Limit p a) : card (joint p [a])<price p [a] := by
  rw [h.count,price,costCons,costNil]; omega

theorem Limit.per (h : Limit p a) : 2≤card (period (joint p [a])) := by
  obtain ⟨d,z,hd⟩ := (obstruction h.ok (by have := h.small; omega) h.bad).2
  have := inc (A:=fun x => x=0) (B:=period (joint p [a]))
    (by rintro _ rfl; exact (perSub _).zero) z hd
  have := positive (A:=fun x : G => x=0) rfl
  omega

theorem Limit.perm (h : Limit p a) (e : p.Perm q) : Limit q a := by
  have t := permSums e
  have z : joint p [a]=joint q [a] := by unfold joint; rw [t.1]
  refine ⟨⟨t.2.2.mp h.ok.1,h.ok.2.1,by rw [←t.1]; exact h.ok.2.2⟩,
    by rw [←z,h.count,e.length_eq],?_⟩
  rintro ⟨d,n,m,c,b,f,s⟩
  exact h.bad ⟨d,n,m,c.perm e.symm,b,f,z.trans s⟩

theorem Limit.drop (h : Limit (x::p) a) (out : ¬period (joint (x::p) [a]) x) :
    Limit p a ∧ period (joint p [a])=period (joint (x::p) [a]) ∧
    card (period (joint (x::p) [a]))=2 := by
  have hi := largeStep out
  have lo := h.per
  have t := h.count
  rw [List.length_cons] at t
  have g := (goodFree.mp h.ok).2.1
  have bad : ¬Lift p [a] := fun w => h.bad (extendLetter h.ok w (by
    rw [massCons,massNil]; have := a.long; omega))
  have u : ¬card (joint p [a])+2≤price p [a] := fun e => bad (inverse g e)
  rw [price,costCons,costNil] at u
  have r : Limit p a := ⟨g,by omega,bad⟩
  have sub (y) (b : period (joint p [a]) y) : period (joint (x::p) [a]) y := by
    rw [freeCons]; exact periodsInherited b
  have := r.per
  exact ⟨r,funext fun z => propext ⟨sub _,exhaust sub (by omega) _⟩,by omega⟩

theorem Limit.inside (_h : Limit p a) (all : ∀ x∈p, period (joint p [a]) x) :
    ∀ x, sums p x → period (joint p [a]) x := by
  suffices ∀ (H : G → Prop), Sub H → ∀ q : List G, (∀ x∈q, H x) → ∀ y, sums q y → H y from
    this _ (perSub _) _ all
  intro H s q
  induction q with
  | nil => rintro _ y (e : y=0); rw [e]; exact s.zero
  | cons y q ih =>
    rintro b _ ⟨u,v,k,c,rfl⟩
    apply s.add _ (ih (fun x h => b x (by simp [h])) _ c)
    rcases eitherStep k with rfl|rfl
    · exact s.zero
    exact b _ (by simp)

theorem Limit.branch (h : Limit p a) :
    (∀ x∈p, period (joint p [a]) x) ∨ ∃ x q, p.Perm (x::q) ∧
      Limit q a ∧ period (joint q [a])=period (joint p [a]) ∧
      card (period (joint p [a]))=2 := by
  by_cases t : ∀ x∈p, period (joint p [a]) x
  · exact .inl t
  obtain ⟨x,hx,u⟩ : ∃ x∈p, ¬period (joint p [a]) x := by
    apply Classical.byContradiction; intro w
    exact t (fun a b => Classical.byContradiction fun z => w ⟨_,b,z⟩)
  obtain ⟨l,r,rfl⟩ := List.append_of_mem hx
  have w : (l++x::r).Perm (x::(l++r)) := List.perm_middle
  have e : joint (l++x::r) [a]=joint (x::(l++r)) [a] := by
    unfold joint; rw [(permSums w).1]
  rw [e] at u ⊢
  exact .inr ⟨_,_,w,(h.perm w).drop u⟩

theorem Limit.baseTwo (h : Limit p a) (two : card (period (joint p [a]))=2) :
    card a.set=a.n+1 ∧ period a.set=period (joint p [a]) := by
  generalize e : p.length=n
  induction n using Nat.strongRecOn generalizing p with
  | ind n ih =>
    cases p with
    | nil =>
      have u := h.count
      rw [jointNil,one] at u ⊢
      exact ⟨by simpa using u,rfl⟩
    | cons x p =>
      rcases h.branch with all|⟨y,q,t,b,c,_⟩
      · have no : ¬Sub (joint (x::p) [a]) := by
          intro s
          have m (y) (v : joint (x::p) [a] y) : period (joint (x::p) [a]) y :=
            invariant (fun _ u => s.add u v)
          have := mono m
          have := h.count
          have := a.long
          omega
        have := (twoCosets h.ok (h.inside all) h.small (by simp) no).2.1
        have := h.count
        have := a.long
        rw [List.length_cons] at *
        omega
      have z := t.length_eq
      simp only [List.length_cons] at e z
      rw [←c]
      exact ih q.length (by omega) b (by rw [c,two]) rfl
#print axioms Limit.baseTwo


theorem Limit.dropFirst (h : Limit (x::p) a) (two : card (period (joint (x::p) [a]))=2) :
    Limit p a ∧ period (joint p [a])=period (joint (x::p) [a]) := by
  obtain ⟨f,_,ap⟩ := goodFree.mp h.ok
  have no : ¬period (joint (x::p) [a]) x := by
    rw [←(h.baseTwo two).2]
    intro e
    have u := (e (-x)).mpr (by rw [neg_add]; exact base _)
    have t : joint p [a] (-x) := by rw [cons]; exact subLeft _ (first _ _) _ u
    exact unit f (by omega) (ap _ _ (single _) t (rn _)).1
  have t := h.drop no
  exact ⟨t.1,t.2.1⟩

theorem Limit.one (h : Limit p a) (two : card (period (joint p [a]))=2) (hx : x∈p) :
    Limit [x] a ∧ period (joint [x] [a])=period (joint p [a]) := by
  obtain ⟨l,r,rfl⟩ := List.append_of_mem hx
  have e : (l++x::r).Perm ((l++r)++[x]) := by
    rw [List.append_assoc]
    exact List.Perm.append_left _ (List.perm_append_comm (l₁:=[x]))
  have t : joint (l++x::r) [a]=joint ((l++r)++[x]) [a] := by
    unfold joint; rw [(permSums e).1]
  rw [t] at two ⊢
  have w := h.perm e
  clear h t e
  generalize l++r=q at w two ⊢
  induction q with
  | nil => exact ⟨w,rfl⟩
  | cons y q ih =>
    rw [List.cons_append] at w two ⊢
    obtain ⟨v,b⟩ := w.dropFirst two
    rw [←b]
    exact ih v (by rw [b,two])

theorem Limit.pred (h : Limit [x] a) (two : card (period (joint [x] [a]))=2) :
    ¬a.set (-x) ∧ ∀ y, a.set y → ¬period a.set y → a.set (y+ -x) := by
  obtain ⟨f,_,ap⟩ := goodFree.mp h.ok
  rw [jointNil,WordSum.one] at ap
  have neg : ¬a.set (-x) := fun t => unit f (by omega) (ap _ _ (single _) t (rn _)).1
  have u := h.baseTwo two
  refine ⟨neg,?_⟩
  let T (y) := a.set (-x+y)
  let P := period a.set
  have eq : card T=card a.set := translateCard _ _
  have size : card P=2 := by unfold P; rw [u.2,two]
  have dis (y) (t : T y) (r : P y) : False := neg ((r _).mpr t)
  have c := disjointSize dis
  have v := h.count
  simp only [List.length_cons,List.length_nil] at v
  have sub (y) (z : T y ∨ P y) : joint [x] [a] y := by
    rw [freeCons,jointNil,WordSum.one]
    rcases z with t|p
    · exact ⟨x,_,single _,t,by rw [←add_assoc,rn,zero_add]⟩
    exact subRight (origin _ _) _ _ (by simpa only [zero_add] using (p 0).mp (base _))
  intro y hy no
  have r : joint [x] [a] y := by rw [cons]; exact subLeft _ (first _ _) _ hy
  rw [add_comm]
  have := u.1
  exact (exhaust sub (by omega) _ r).resolve_right no

#print axioms Limit.pred

end Single
end Mixed
end WordSum
