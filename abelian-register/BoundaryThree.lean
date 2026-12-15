import BoundaryPair
namespace WordSum
open UniqueSum UniqueSum.Group
open Slope (mul mul_add delta delta_eq delta_spec cancelR imageLower imageExhaust shortCover)
open RegisterLower (rightZero cancel)
variable {G : Type} [Group G]
variable {A B C : G → Prop} {a b : Row G} {l r t : List (Row G)}
  {d e : G} {i j n m k L J : Nat}
namespace Mixed
variable {X Y D U : G → Prop} {x y z : G} {p q w : List G} {u v b c : Nat}

/-- A long word protruding beyond the period group can have only this form. -/
structure Triangle (a : Row G) (P : G → Prop) (d x : G) : Prop where
  len : a.n=3
  size : card P=3
  inside : P d
  nz : d≠0
  ne : d≠ -d
  outside : ¬P x
  all : ∀ v, P v → v=0 ∨ v=d ∨ v= -d
  shape : ∀ v, a.set v ↔ v=0 ∨ v=d ∨ P (v+ -x)

theorem smallAlternative {H : G → Prop} (w : Walk X n) (small : card X<2*n)
    (s : Sub H) (b : Big H) (cr : Critical X a.set) (thin : Thin a)
    (f : OutFull a.set H) (o : a.set x) (nx : ¬H x)
    (outside : ¬∀ y, a.set y → period (plus X a.set) y) :
    ∃ d x, Triangle a (period (plus X a.set)) d x := by
  have sz := Nat.le_of_eq thin.1
  have den := denseCoset s b sz f o nx
  obtain ⟨e,⟨ae,he⟩,en⟩ := twoInside s b sz f
  have hit : Big (fun y => X y ∧ H y) := by
    apply Classical.byContradiction
    intro no
    have out (v) (hv : X v) (nv : v≠0) : ¬H v := fun t => no ⟨_,⟨hv,t⟩,nv⟩
    exact notIsolated w cr.1 small ⟨e,en,fun g => out _ g en he,
      fun g => out _ g (negNe en) (s.neg he),
      fun v hv ne => absorb s cr f _ hv (out _ hv ne) _ ae he⟩
  obtain ⟨d,⟨xd,hd⟩,nz⟩ := hit
  have miss : ¬a.set (-d) := fun g => nz (cr.2.2.1 _ _ xd g (rn _)).1
  have tri := threeOnly w small s cr f den xd hd nz
  have eq : e=d := (tri e he).resolve_left en |>.resolve_right (fun h => miss (h ▸ ae))
  subst e
  have ne : d≠ -d := fun h => miss (h ▸ ae)
  have shape (v) : a.set v ↔ v=0 ∨ v=d ∨ H (v+ -x) := by
    constructor
    · intro hv
      by_cases t : H v
      · rcases tri _ t with rfl|rfl|rfl
        · exact .inl rfl
        · exact .inr (.inl rfl)
        exact (miss hv).elim
      exact .inr (.inr (outsideOne s b sz f o nx (s.neg hd) miss _ hv t))
    rintro (rfl|rfl|h)
    · exact base _
    · exact ae
    have t := f x o nx _ h
    rwa [add_comm x,shiftFwd] at t
  have five : card a.set≤5 := shortCover a.set [0,d,x,x+d,x+ -d] (by
    intro v hv
    rcases (shape v).mp hv with rfl|rfl|g
    · simp
    · simp
    have t : x+(v+ -x)=v := by rw [add_comm,shiftFwd]
    rcases tri _ g with z|z|z <;> rw [z] at t <;> simp [←t,rightZero])
  let P := period (plus X a.set)
  have pd : P d := by
    apply invariant
    rintro _ ⟨u,v,hu,hv,rfl⟩
    by_cases h : H v
    · rcases tri _ h with q|q|q
      · subst v; rw [rightZero]; exact ⟨_,_,hu,ae,rfl⟩
      · subst v
        by_cases k : H u
        · have t := s.add (s.add k hd) hd
          rcases tri _ t with z|z|z
          · rw [z]; exact subLeft _ cr.2.1 _ cr.1
          · rw [z]; exact subLeft _ cr.2.1 _ xd
          have dd : d+d= -d := by
            rcases tri _ (s.add hd hd) with e|e|e
            · exact (ne (negEq e)).elim
            · exact (nz (cancel _ _ _ (e.trans (rightZero _).symm))).elim
            exact e
          exact ⟨_,_,xd,ae,dd.trans z.symm⟩
        exact ⟨_,_,absorb s cr f _ hu k _ ae hd,ae,rfl⟩
      exact (miss (q ▸ hv)).elim
    exact ⟨_,_,hu,f _ hv h _ hd,(add_assoc _ _ _).symm⟩
  have low := threeSize (perSub _) pd nz ne
  have high := periodGap cr outside ae nz pd
  have sub (v) (h : H v) : P v := by
    rcases tri _ h with rfl|rfl|rfl
    · exact (perSub _).zero
    · exact pd
    exact (perSub _).neg pd
  have rev := exhaust sub (by have := threeSize s hd nz ne; unfold P; omega)
  have pl := a.long
  have cardA := thin.1
  exact ⟨d,x,by omega,by omega,pd,nz,ne,fun t => nx (rev _ t),fun v t => tri _ (rev v t),
    fun v => by rw [shape,show H (v+ -x) ↔ P (v+ -x) from ⟨sub _,rev _⟩]⟩


theorem EdgeCase.row (g : EdgeCase p (a::l)) :
    (∀ y, a.set y → period (joint p (a::l)) y) ∨
    ∃ d x, Triangle a (period (joint p (a::l))) d x := by
  obtain ⟨t,h,_,cr⟩ := g.pair
  have r := (goodCons.mp g.ok).1
  have le := ceiling p l
  have z := g.many
  rw [List.length_cons] at z
  have small : card (joint p l)<2*(mass l+p.length) := by omega
  rw [cons,plusSwap]
  by_cases out : ∀ y, a.set y → period (plus (joint p l) a.set) y
  · exact .inl out
  rcases wordCases cr with a|i|p|⟨H,s,b,f,u⟩
  · exact (t.2 a).elim
  · exact (notIsolated r.walk (first _ _) small i).elim
  · exact (out p).elim
  obtain ⟨x,o,nx⟩ : ∃ x, a.set x ∧ ¬H x := by
    apply Classical.byContradiction
    intro no
    exact u (fun y h => Classical.byContradiction fun t => no ⟨_,h,t⟩)
  exact .inr (smallAlternative r.walk small s b cr t f o nx out)

theorem EdgeCase.periods (g : EdgeCase p l) : 3≤card (period (joint p l)) := by
  cases l with
  | nil => have := g.many; simp at this
  | cons a l =>
    rcases g.row with h|⟨_,_,h⟩
    · have := mono h
      have := rowSize a
      have := a.long
      omega
    exact Nat.le_of_eq h.size.symm

theorem stepCost (g : Good (x::p) l) :
    card (joint p l)+card (period (joint p l))≤card (joint (x::p) l) := by
  obtain ⟨f,_,v⟩ := goodFree.mp g
  have inc : ∀ y, joint p l y → joint (x::p) l y := by
    rw [freeCons]; exact subRight (origin _ _) _
  have cut := minusSize inc
  have gap : ∃ z, joint p l z ∧ ¬joint p l (x+z) := by
    apply Classical.byContradiction
    intro no
    have per : period (joint p l) x := invariant (fun y h => by
      rw [add_comm]; exact Classical.byContradiction (fun t => no ⟨_,h,t⟩))
    have u := (per (-x)).mpr (by rw [neg_add]; exact first _ _)
    exact unit f (by omega) (v _ _ (single _) u (rn _)).1
  obtain ⟨z,hz,no⟩ := gap
  have sub : ∀ y, period (joint p l) (-(x+z)+y) → joint (x::p) l y ∧ ¬joint p l y := by
    intro y hy
    have eq : x+z+(-(x+z)+y)=y := by rw [←add_assoc,rn,zero_add]
    constructor
    · rw [freeCons]
      exact ⟨x,_,single _,(hy z).mp hz,by rwa [←add_assoc]⟩
    intro a
    exact no ((hy _).mpr (by rwa [eq]))
  have := mono sub
  rw [translateCard] at this
  omega

#print axioms EdgeCase.row
#print axioms EdgeCase.periods

end Mixed
end WordSum
