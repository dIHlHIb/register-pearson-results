import SharpFamily
namespace WordSum
open UniqueSum UniqueSum.Group
open Slope (mul mul_add delta delta_eq delta_spec cancelR imageLower imageExhaust shortCover)
open RegisterLower (rightZero cancel)
variable {G : Type} [Group G]
variable {A B C : G → Prop} {a b : Row G} {l r t : List (Row G)}
  {d e : G} {i j n m k L J : Nat}

/-- Increasing prefix path with all its forward differences in B. -/
structure Walk (B : G → Prop) (n : Nat) where
  p : Nat → G
  start : p 0=0
  step : ∀ i j, i<j → j≤n → ∃ z, B z ∧ z≠0 ∧ p j=z+p i

def rowWalk (a : Row G) : Walk a.set a.n where
  p := a.p
  start := a.start
  step i j h u := by
    have e := (delta_spec (a.p j) (a.p i)).symm
    refine ⟨_,.inr ⟨i,j,h,u,e⟩,?_,e⟩
    intro z
    rw [z,zero_add] at e
    exact a.distinct i j h u e.symm

namespace Walk
variable (p : Walk B n)
theorem diff (h : i<j) (u : j≤n) : p.p i≠p.p j := by
  obtain ⟨z,_,ne,e⟩ := p.step i j h u
  intro eq
  exact ne (cancelR _ _ _ (e.symm.trans (eq.symm.trans (zero_add _).symm)))

theorem belongs (h : 0<i) (u : i≤n) : B (p.p i) ∧ p.p i≠0 := by
  obtain ⟨z,hb,ne,e⟩ := p.step 0 i h u
  rw [p.start,rightZero] at e; subst z
  exact ⟨hb,ne⟩

theorem index (x : G) (h : i≤n) (g : j≤n) (e : p.p i+x=p.p j+x) : i=j := by
  have eq := cancelR _ _ _ e
  rcases Nat.lt_trichotomy i j with lt|same|gt
  · exact (p.diff lt g eq).elim
  · exact same
  exact (p.diff gt h eq.symm).elim

def join (s : Walk A m) (t : Walk B n) (a : A 0) (b : B 0) (ok : apart A B) :
    Walk (plus A B) (m+n) where
  p i := if i≤m then s.p i else s.p m+t.p (i-m)
  start := by simp [s.start]
  step i j ij jn := by
    by_cases hj : j≤m
    · obtain ⟨z,hz,ne,e⟩ := s.step i j ij hj
      exact ⟨z,⟨z,0,hz,b,rightZero _⟩,ne,by simp [hj,show i≤m by omega,e]⟩
    rw [if_neg hj]
    by_cases hi : i≤m
    · rw [if_pos hi]
      obtain ⟨y,hy,ne,eq⟩ := t.step 0 (j-m) (by omega) (by omega)
      rw [t.start,rightZero] at eq
      obtain ⟨x,hx,ex⟩ : ∃ x, A x ∧ s.p m=x+s.p i := by
        by_cases hi : i=m
        · exact ⟨0,a,by rw [hi,zero_add]⟩
        obtain ⟨x,hx,_,e⟩ := s.step i m (by omega) (by omega)
        exact ⟨x,hx,e⟩
      exact ⟨x+y,⟨x,y,hx,hy,rfl⟩,fun bad => ne (ok _ _ hx hy bad).2,
        by rw [eq,ex,add_assoc,add_comm (s.p i),add_assoc]⟩
    obtain ⟨z,hz,ne,e⟩ := t.step (i-m) (j-m) (by omega) (by omega)
    exact ⟨z,⟨0,z,a,hz,zero_add _⟩,ne,
      by rw [if_neg hi,e,←add_assoc,add_comm (s.p m) z,add_assoc]⟩
end Walk

def whole : (l : List (Row G)) → safe l → Walk (reach l) (mass l)
  | [],_ => ⟨fun _ => 0,rfl,fun i j h g => by rw [massNil] at g; omega⟩
  | a::l,h => Walk.join (rowWalk a) (whole l h.1) (base _) (member _) h.2

/-- A path and its nontrivial translate, omitting their initial points. -/
theorem doubleWalk (w : Walk B n) (d : G) (ne : d≠0)
    (out : ¬B d) (back : ¬B (-d)) (zero : A 0)
    (inc : ∀ i, 0<i → i≤n → A (w.p i) ∧ A (w.p i+d)) : 2*n+1≤card A := by
  have dis (i j) (hi : i≤n) (hj : j≤n) : w.p i≠w.p j+d := by
    intro same
    rcases Nat.lt_trichotomy i j with lt|eq|gt
    · obtain ⟨z,hz,_,e⟩ := w.step i j lt hj
      rw [add_comm (w.p j)] at same
      have s : z= -d := cancelR _ _ (w.p i)
        (by rw [←e,show -d+w.p i=w.p j by rw [same,←add_assoc,neg_add,zero_add]])
      exact back (s ▸ hz)
    · subst i
      exact ne (cancel _ _ _ (same.symm.trans (rightZero _).symm))
    obtain ⟨z,hz,_,e⟩ := w.step j i gt hi
    rw [add_comm (w.p j)] at same
    have v : z=d := cancelR _ _ _ (e.symm.trans same)
    exact out (v ▸ hz)
  let f (i : Nat) := if i≤n then w.p i else w.p (i-n)+d
  have step (i j : Nat) (lt : i<j) (hi : j<2*n+1) : f i≠f j := by
    unfold f
    split <;> split
    · exact w.diff lt (by omega)
    · exact dis _ _ (by omega) (by omega)
    · omega
    intro e
    exact w.diff (show i-n<j-n by omega) (by omega) (cancelR _ _ _ e)
  apply Nat.le_trans (imageLower f _ step)
  apply mono
  rintro _ ⟨j,h,rfl⟩
  unfold f
  split
  · by_cases hj : j=0
    · rwa [hj,w.start]
    exact (inc _ (by omega) (by omega)).1
  exact (inc _ (by omega) (by omega)).2

def Periodic (A : G → Prop) := ∃ d : G, d≠0 ∧ ∀ x, A x ↔ A (x+d)
def Isolated (A : G → Prop) := ∃ d : G, d≠0 ∧ ¬A d ∧ ¬A (-d) ∧
  ∀ x, A x → x≠0 → A (x+d)

theorem isolatedSize (s : safe l) (h : Isolated (reach l)) :
    2*mass l+1≤card (reach l) := by
  obtain ⟨d,ne,h,b,e⟩ := h
  apply doubleWalk (whole l s) d ne h b (member _)
  intro i u v
  have t := (whole l s).belongs u v
  exact ⟨t.1,e _ t.1 t.2⟩

theorem periodicGrow (w : Walk B n) (az : A 0) (bz : B 0)
    (ap : apart A B) (h : Periodic A) :
    card A+2*n≤card (plus A B) := by
  obtain ⟨d,ne,r⟩ := h
  have ad : A d := by simpa [zero_add] using (r _).mp az
  have na : A (-d) := (r _).mpr (by rwa [neg_add])
  have out : ¬ B d := fun hb => ne (ap _ _ na hb (neg_add _)).2
  have back : ¬ B (-d) := fun hb => ne (ap _ _ ad hb ((add_comm _ _).trans (neg_add _))).1
  let C (x : G) := B x ∨ ∃ y, B y ∧ y≠0 ∧ x=y+d
  have cz : C 0 := .inl bz
  have low : 2*n+1≤card C := by
    apply doubleWalk w d ne out back cz
    intro i u v
    have h := w.belongs u v
    exact ⟨.inl h.1,.inr ⟨_,h.1,h.2,rfl⟩⟩
  have move (x y : G) : x+(y+d)=x+d+y := by rw [add_assoc,add_comm d y]
  have acc : apart A C := by
    rintro x y hx (hy|⟨z,hz,ne,rfl⟩) e
    · exact ap x y hx hy e
    rw [move] at e
    exact (ne (ap _ _ ((r _).mp hx) hz e).2).elim
  have sub : card (plus A C)≤card (plus A B) := by
    apply mono
    rintro _ ⟨x,y,hx,(hy|⟨z,hz,_,rfl⟩),rfl⟩
    · exact ⟨_,_,hx,hy,rfl⟩
    exact ⟨_,_,(r _).mp hx,hz,(move _ _).symm⟩
  have := scherk _ _ az cz acc
  omega

#print axioms periodicGrow
#print axioms isolatedSize
end WordSum
