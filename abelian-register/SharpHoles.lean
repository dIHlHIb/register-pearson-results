import SharpChain
namespace WordSum
open UniqueSum UniqueSum.Group
open Slope (mul mul_add delta delta_eq delta_spec cancelR imageLower imageExhaust shortCover)
open RegisterLower (rightZero cancel)
variable {G : Type} [Group G]
variable {A B C : G → Prop} {a b : Row G} {l r t : List (Row G)}
  {d e : G} {i j n m k L J : Nat}
variable {H K P Q X Y U V D : G → Prop} {x y z v w : G}

def Missing (a : Row G) (x : G) := a.set x ∧ ¬Slope.imageN a.p (a.n+1) x

theorem missingUnique (sz : card a.set≤a.n+2) (u : Missing a x)
    (v : Missing a y) : x=y := by
  let P := Slope.imageN a.p (a.n+1)
  have low := imageLower a.p (a.n+1) (fun i j h g => a.distinct i j h (by omega))
  have sub : ∀ z, P z → a.set z := by rintro _ ⟨i,h,rfl⟩; exact pref _ (by omega)
  let Q (z : G) := P z ∨ z=x
  have t := inc (A:=P) (B:=Q) (fun _ h => .inl h) u.2 (.inr rfl)
  have s : ∀ z, Q z → a.set z := by
    rintro z (h|rfl)
    · exact sub _ h
    exact u.1
  have q := exhaust s (by unfold P at t; omega) _ v.1
  exact q.elim (fun p => (v.2 p).elim) Eq.symm

theorem differentCoset (a : Row G) (s : Sub H)
    (only : ¬Big (fun x => a.set x ∧ H x))
    (p : Slope.imageN a.p (a.n+1) x) (q : Slope.imageN a.p (a.n+1) y)
    (h : H (y+ -x)) : x=y := by
  obtain ⟨i,u,rfl⟩ := p
  obtain ⟨j,v,rfl⟩ := q
  rcases Nat.lt_trichotomy i j with lt|e|gt
  · have r : a.set (delta (a.p j) (a.p i)) :=
      .inr ⟨i,j,lt,by omega,(delta_spec _ _).symm⟩
    have eq : delta (a.p j) (a.p i)=0 :=
      Classical.byContradiction (fun n => only ⟨_,⟨r,h⟩,n⟩)
    exact ((zero_add _).symm.trans ((delta_eq _ _ _).mp eq).symm)
  · rw [e]
  have r : a.set (delta (a.p i) (a.p j)) :=
    .inr ⟨j,i,gt,by omega,(delta_spec _ _).symm⟩
  have z := s.neg h
  rw [negSwap,doubleNeg] at z
  have eq : delta (a.p i) (a.p j)=0 :=
    Classical.byContradiction (fun n => only ⟨_,⟨r,z⟩,n⟩)
  exact ((delta_eq _ _ _).mp eq).trans (zero_add _)

theorem twoInside (s : Sub H) (b : Big H) (sz : card a.set≤a.n+2)
    (full : OutFull a.set H) : Big (fun x => a.set x ∧ H x) := by
  apply Classical.byContradiction
  intro no
  obtain ⟨z,hz,ne⟩ := b
  have gap (x) (hx : a.set x) (nx : x≠0) : Missing a x ∨ Missing a (x+z) := by
    by_cases p : Slope.imageN a.p (a.n+1) x
    · right
      have outside : ¬H x := fun h => no ⟨_,⟨hx,h⟩,nx⟩
      refine ⟨full x hx outside z hz,?_⟩
      intro q
      have e := differentCoset a s no p q (by rw [add_comm x,shiftBack]; exact hz)
      exact ne (cancel _ _ _ (e.symm.trans (rightZero _).symm))
    exact .inl ⟨hx,p⟩
  have l := a.long
  have m : ∃ w, Missing a w := by
    have one := (rowWalk a).belongs (show 0<1 by omega) (by omega)
    exact (gap (a.p 1) one.1 one.2).elim (fun h => ⟨_,h⟩) (fun h => ⟨_,h⟩)
  obtain ⟨w,h⟩ := m
  have u := shortCover a.set [0,w,w+ -z] (by
    intro x hx
    by_cases nx : x=0
    · simp [nx]
    rcases gap _ hx nx with p|p
    · simp [missingUnique sz p h]
    have e : x=w+ -z := by rw [←missingUnique sz p h,shiftBack]
    simp [e])
  have := rowSize a
  simp only [List.length_cons,List.length_nil] at u
  omega

theorem firstHit (P : Nat → Prop) (h : P n) :
    ∃ i, i≤n ∧ P i ∧ ∀ j, P j → i≤j := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases b : ∃ i, i<n ∧ P i
    · obtain ⟨i,p,t⟩ := b
      obtain ⟨j,u,v,w⟩ := ih _ p t
      exact ⟨_,by omega,v,w⟩
    exact ⟨_,Nat.le_refl _,h,fun j u => Nat.le_of_not_lt (fun t => b ⟨j,t,u⟩)⟩

def Dense (B H : G → Prop) := ∀ x y, H x → H y → ¬B x → ¬B y → x=y

theorem cosetWitness (s : Sub H) (b : Big H) (sz : card a.set≤a.n+2)
    (full : OutFull a.set H) (o : a.set v) (out : ¬H v) :
    ∃ w, H (w+ -v) ∧ ∀ x, H x → ¬a.set x → Missing a (x+w) := by
  let hit (i : Nat) := H (a.p i+ -v)
  have seen : ∃ i, i≤a.n ∧ hit i := by
    obtain ⟨z,hz,ne⟩ := b
    have t := full v o out z hz
    by_cases p : Slope.imageN a.p (a.n+1) v
    · obtain ⟨i,u,e⟩ := p
      exact ⟨i,by omega,by unfold hit; rw [←e,rn]; exact s.zero⟩
    have q : Slope.imageN a.p (a.n+1) (v+z) := by
      apply Classical.byContradiction
      intro no
      have e := missingUnique sz ⟨o,p⟩ ⟨t,no⟩
      exact ne (cancel _ _ _ (e.symm.trans (rightZero _).symm))
    obtain ⟨i,u,e⟩ := q
    exact ⟨i,by omega,by unfold hit; rw [←e,add_comm v,shiftBack]; exact hz⟩
  obtain ⟨i,u,h⟩ := seen
  obtain ⟨j,r,g,w⟩ := firstHit _ h
  have vout : ¬H (a.p j) := by
    intro t
    have e := s.add (s.neg g) t
    rw [negSwap,doubleNeg,shiftFwd] at e
    exact out e
  have lost (x) (hx : H x) (no : ¬a.set x) : Missing a (x+a.p j) := by
    refine ⟨by rw [add_comm]; exact full _ (pref _ (by omega)) vout _ hx,?_⟩
    rintro ⟨k,t,e⟩
    have le := w k (by unfold hit; rw [←e,add_assoc]; exact s.add hx g)
    apply no
    by_cases eq : j=k
    · rw [eq] at e
      exact .inl (cancelR _ _ _ (e.trans (zero_add _).symm))
    exact .inr ⟨j,k,by omega,by omega,e.symm⟩
  exact ⟨_,g,lost⟩

theorem denseCoset (s : Sub H) (b : Big H) (sz : card a.set≤a.n+2)
    (full : OutFull a.set H) (o : a.set v) (out : ¬H v) : Dense a.set H := by
  obtain ⟨_,_,lost⟩ := cosetWitness s b sz full o out
  intro x y hx hy p q
  exact cancelR _ _ _ (missingUnique sz (lost x hx p) (lost y hy q))

#print axioms twoInside
#print axioms denseCoset

end WordSum
