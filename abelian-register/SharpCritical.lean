import SharpHoles
namespace WordSum
open UniqueSum UniqueSum.Group
open Slope (mul mul_add delta delta_eq delta_spec cancelR imageLower imageExhaust shortCover)
open RegisterLower (rightZero cancel)
variable {G : Type} [Group G]
variable {A B C : G → Prop} {a b : Row G} {l r t : List (Row G)}
  {d e : G} {i j n m k L J : Nat}
variable {H K P Q X Y U V D : G → Prop} {x y z v w : G}

/-- Saturating the first summand away from zero gives no slack.
In particular, outside the subgroup it already absorbs the zero part of B. -/
theorem absorb (s : Sub H) (h : Critical A B) (f : OutFull B H) :
    ∀ x, A x → ¬H x → ∀ y, B y → H y → A (x+y) := by
  let T (z : G) := A z ∨ ∃ x y, A x ∧ ¬H x ∧ H y ∧ x+y=z
  obtain ⟨a,b,ap,e⟩ := h
  have sub : ∀ z, A z → T z := fun _ => Or.inl
  have ok : apart T B := by
    rintro _ v (hu|⟨x,y,hx,nx,hy,rfl⟩) hv z
    · exact ap _ _ hu hv z
    have nv : ¬H v := fun g => nx ((s.move hy).mp
      ((s.move g).mp (z.symm ▸ s.zero)))
    rw [add_assoc,add_comm y] at z
    exact (nx ((ap x _ hx (f v hv nv y hy) z).1.symm ▸ s.zero)).elim
  have cut : ∀ z, plus T B z ∧ ¬plus A B z → T z ∧ ¬A z := by
    rintro _ ⟨⟨u,v,hu,hv,rfl⟩,no⟩
    refine ⟨?_,fun q => no (subLeft _ b _ q)⟩
    rcases hu with u|⟨x,y,hx,nx,hy,rfl⟩
    · exact (no ⟨_,_,u,hv,rfl⟩).elim
    by_cases g : H v
    · exact .inr ⟨_,_,hx,nx,s.add hy g,(add_assoc _ _ _).symm⟩
    exact (no ⟨_,_,hx,f v hv g y hy,by rw [add_comm v,add_assoc]⟩).elim
  have p := minusSize sub
  have q := minusSize (plusMono sub B)
  have := scherk _ _ (sub _ a) b ok
  intro x hx nx y hy g
  apply Classical.byContradiction
  intro no
  exact (exhaust cut (by omega) _ ⟨.inr ⟨_,_,hx,nx,g,rfl⟩,no⟩).2 ⟨_,_,hx,hy,rfl⟩

theorem alternatives (s : Sub H) (h : Critical A B) (f : OutFull B H)
    (big : Big (fun x => B x ∧ H x)) (den : Dense B H) :
    Isolated A ∨ Periodic (plus A B) := by
  obtain ⟨d,⟨bd,hd⟩,nz⟩ := big
  by_cases q : Big (fun x => A x ∧ H x)
  · obtain ⟨v,⟨av,hv⟩,nv⟩ := q
    have cover (x) (hx : H x) : plus A B x := by
      by_cases m : B x
      · exact subRight h.1 B _ m
      have e : B (x+ -v) := by
        apply Classical.byContradiction
        intro no
        have r := den _ _ hx (s.add hx (s.neg hv)) m no
        exact negNe nv (cancel _ _ _ (r.symm.trans (rightZero _).symm))
      exact ⟨_,_,av,e,by rw [add_comm,shiftFwd]⟩
    right
    refine ⟨d,nz,invariant ?_⟩
    rintro _ ⟨x,y,hx,hy,rfl⟩
    by_cases gy : H y
    · by_cases gx : H x
      · exact cover _ (s.add (s.add gx gy) hd)
      exact ⟨_,_,absorb s h f x hx gx d bd hd,hy,by rw [add_assoc,add_comm d,add_assoc]⟩
    exact ⟨_,_,hx,f y hy gy d hd,(add_assoc _ _ _).symm⟩
  have out (x) (hx : A x) (ne : x≠0) : ¬H x := fun t => q ⟨_,⟨hx,t⟩,ne⟩
  exact .inl ⟨_,nz,fun g => out _ g nz hd,fun g => out _ g (negNe nz) (s.neg hd),
    fun x hx ne => absorb s h f _ hx (out _ hx ne) _ bd hd⟩

theorem fullCase (s : Sub H) (h : Critical A a.set) (f : OutFull a.set H)
    (b : Big H) (sz : card a.set≤a.n+2) (no : ¬∀ z, a.set z → H z) :
    Isolated A ∨ Periodic (plus A a.set) := by
  apply alternatives s h f (twoInside s b sz f)
  by_cases u : ∃ z, a.set z ∧ ¬H z
  · obtain ⟨z,hz,q⟩ := u
    exact denseCoset s b sz f hz q
  exact (no (fun z hz => Classical.byContradiction (fun q => u ⟨z,hz,q⟩))).elim

theorem allPeriods (h : Critical A B) (sat : ∀ z, spanOf B z → plus A B z)
    (hx : B x) : period (plus A B) x := by
  have s := spanSub B
  have r := (restrict h s (fun _ => gen)).2
  apply invariant
  rintro _ ⟨u,v,hu,hv,rfl⟩
  by_cases g : spanOf B u
  · exact sat _ (s.add (s.add g (gen hv)) (gen hx))
  exact ⟨_,_,r u hu g _ hx,hv,by rw [add_assoc,add_comm x,add_assoc]⟩

theorem wordCases (h : Critical A a.set) :
    Directed a.set ∨ Isolated A ∨ (∀ y, a.set y → period (plus A a.set) y) ∨
    ∃ H, Sub H ∧ Big H ∧ OutFull a.set H ∧ ¬∀ z, a.set z → H z := by
  have n := a.long
  have big : Big a.set := ⟨_,(rowWalk a).belongs (show 0<1 by omega) (by omega)⟩
  let K := spanOf a.set
  have s : Sub K := spanSub _
  obtain ⟨r,rest⟩ := restrict h s (fun _ => gen)
  by_cases q : Big (fun x => A x ∧ K x)
  · obtain ⟨X,sub,m⟩ := atomExists r q
    obtain ⟨x,p⟩ : ∃ x, punct X x := m.big
    by_cases b : Big (period (punct X))
    · right
      right; right
      refine ⟨_,perSub _,b,atomFull m,?_⟩
      intro t
      exact noPeriod p ((sub _ p.1).2 _ (perSub _) t)
    obtain ⟨v,e⟩ := findExit m
    by_cases z : v=0
    · subst v
      obtain ⟨sat,f⟩ := atomZero m b e
      by_cases inside : ∀ z, a.set z → spanOf (punct X) z
      · right; right
        left
        intro y hy
        apply allPeriods h _ hy
        intro u hu
        have hy := hu _ (spanSub _) inside
        have t := (sat _ hy 0).mp (subLeft _ m.crit.2.1 _ m.crit.1)
        rw [zero_add] at t
        exact plusMono (fun y g => (sub y g).1) _ _ t
      exact .inr (.inr (.inr ⟨_,spanSub _,⟨_,gen p,p.2⟩,f,inside⟩))
    obtain ⟨f,w⟩ := atomChain m p (atomSingle m b e z p)
    by_cases inside : ∀ z, a.set z → singleSpan x z
    · exact .inl (w inside)
    exact .inr (.inr (.inr ⟨_,spanSub _,⟨_,genSelf _,p.2⟩,f,inside⟩))
  obtain ⟨x,hx,nz⟩ := big
  have out (y) (hy : A y) (ne : y≠0) : ¬K y := fun t => q ⟨_,⟨hy,t⟩,ne⟩
  exact .inr (.inl ⟨x,nz,fun g => out _ g nz (gen hx),
    fun g => out _ g (negNe nz) (s.neg (gen hx)),
    fun y hy ne => rest _ hy (out _ hy ne) x hx⟩)

theorem wordCritical (h : Critical A a.set) (sz : card a.set≤a.n+2) :
    Directed a.set ∨ Isolated A ∨ Periodic (plus A a.set) := by
  rcases wordCases h with d|i|p|⟨_,s,b,f,t⟩
  · exact .inl d
  · exact .inr (.inl i)
  · have := a.long
    have r := (rowWalk a).belongs (show 0<1 by omega) (by omega)
    exact .inr (.inr ⟨_,r.2,p _ r.1⟩)
  exact .inr (fullCase s h f b sz t)

#print axioms wordCases
#print axioms absorb
#print axioms wordCritical

end WordSum
