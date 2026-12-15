import TopRow
namespace Slope.Grid
open UniqueSum UniqueSum.Group Reserve
open RegisterLower (rightZero cancel)
variable {G : Type} [Group G] {d : G} {a b c : Row G} {l r t s : List (Row G)}
  {i j k n m u v x y p w D : Nat}
variable {f : Nat → Nat}


structure Ready (d : G) (l : List (Row G)) : Prop where
  inj : Long d
  many : 96≤l.length
  ok : Valid l (14*l.length)
  rows : ∀ a∈l, Top d a

theorem Ready.perm (h : Ready d l) (p : l.Perm r) : Ready d r :=
  ⟨h.inj,by rw [←p.length_eq]; exact h.many,
   by rw [←p.length_eq]; exact valid_perm p h.ok,fun _ m => h.rows _ (p.mem_iff.mpr m)⟩

theorem Ready.head (h : Ready d (a::l)) : Top d a := h.rows _ (by simp)

theorem Ready.pair (h : Ready d (a::l)) (r : Turn d a i j x y) (b : Row G)
    (m : b∈l) (s : Turn d b j i u v) : x+u≤y+v+56 := by
  obtain ⟨t,p⟩ := expose m
  have k := h.perm (p.cons a)
  obtain ⟨a1,b1,f,e⟩ := plainFlow d (l:=t) (fun c m => k.rows c (by simp [m]))
  have z := (Flow.cons r (Flow.cons s f)).stop k.ok (by omega)
  simp only [List.length_cons] at z
  omega

theorem Ready.oneStep (h : Ready d (a::l)) :
    ∀ x y, Turn d a 1 0 x y → x≤y+57 := by
  have many := h.many
  cases l with
  | nil => simp at many
  | cons b t =>
    have g := h.rows b (by simp)
    obtain ⟨x,y,r,u⟩ := g.down h.inj
    exact fun i j k => by have := h.pair k b (by simp) r; omega

theorem Ready.fwd (h : Ready d (a::l)) (g : Label d a f) (hx : x≤255) (hy : y≤255)
    (big : y+85≤x) : f y+2≤f x := by
  have z := h.head.zero h.inj
  have r := h.head.rad
  have t : B a (delta (a.f x) (a.f y)) :=
    .inr ⟨x,y,⟨hx,hy,by rw [z,zero_add,delta_spec]⟩,by omega⟩
  obtain ⟨k,u,e⟩ := h.head.bd.2 _ t
  have := h.head.endp
  have l1 := g.fill.2.1 x hx
  have l2 := g.fill.2.1 y hy
  have := g.last
  rw [delta_eq,g.atVal x hx,g.atVal y hy,←add_assoc,←mul_add] at e
  have eq := cancelR _ _ _ e
  have step : f x=k+f y := Nat.le_antisymm
    (Nat.le_of_not_gt (fun a => h.inj _ _ a (by omega) eq.symm))
    (Nat.le_of_not_gt (fun a => h.inj _ _ a (by omega) eq))
  by_cases no : f x=f y
  · exact (a.sep x y hx (by omega) (by rw [g.atVal x hx,g.atVal y hy,no])).elim
  by_cases one : f x=f y+1
  · have := h.oneStep _ _ (g.turn z hx hy (by omega))
    omega
  omega

theorem Ready.upTwo (h : Ready d (a::l)) : ∃ x y, Turn d a 2 0 x y ∧ y+85≤x := by
  obtain ⟨f,g⟩ := h.head.label h.inj
  have z := h.head.zero h.inj
  have p := h.fwd g (x:=85) (y:=0) (by decide) (by decide) (by decide)
  have q := h.fwd g (x:=170) (y:=85) (by decide) (by decide) (by decide)
  have u := h.fwd g (x:=255) (y:=170) (by decide) (by decide) (by decide)
  have := g.last
  by_cases k : f 85=f 0+2
  · exact ⟨85,0,g.turn z (by decide) (by decide) (by omega),by omega⟩
  by_cases w : f 170=f 85+2
  · exact ⟨170,85,g.turn z (by decide) (by decide) (by omega),by omega⟩
  exact ⟨255,170,g.turn z (by decide) (by decide) (by omega),by omega⟩

theorem Ready.backOne (h : Ready d (a::l)) (s : Turn d a 0 1 x y) : x≤y := by
  have many := h.many
  match l with
  | [] | [_] => simp at many
  | b::c::r =>
    have k := h.perm (List.Perm.swap b a (c::r))
    obtain ⟨i,j,t,v⟩ := k.upTwo
    obtain ⟨m,n,u,w⟩ := (h.rows c (by simp)).down h.inj
    obtain ⟨k,z,f,e⟩ := plainFlow d (l:=r) (fun c m => h.rows c (by simp [m]))
    have cost := (Flow.cons s (Flow.cons t (Flow.cons u f))).stop h.ok (by omega)
    simp only [List.length_cons] at cost
    omega

theorem Ready.downTwo (h : Ready d (a::l)) (bad : ¬Window d a.f 8) :
    ∃ x y, Turn d a 0 2 x y ∧ y≤x+29 := by
  obtain ⟨f,g⟩ := h.head.label h.inj
  have z := h.head.zero h.inj
  apply Classical.byContradiction
  intro no
  apply bad
  apply highPhase h.inj g.fill g.last g.atVal (Nat.le_of_eq h.head.rad)
  intro x y k hx hy p q e
  by_cases one : k=1
  · have := h.backOne (g.turn z hx hy (by omega))
    have ne : x≠y := by intro t; subst x; omega
    omega
  have t : ¬y≤x+29 := fun b => no ⟨_,_,g.turn z hx hy (by omega),b⟩
  omega

theorem fromWindow (z : a.base=0) (w : Window d a.f 8) :
    ∃ x y, Turn d a 1 0 x y ∧ y+57=x := by
  obtain ⟨h,q,c,g⟩ := w
  have p : h≤5 := by omega
  obtain ⟨_,b,u,e⟩ := g (86-h) (by omega)
  obtain ⟨_,t,r,v⟩ := g (29-h) (by omega)
  refine ⟨86-h,29-h,⟨d,⟨by omega,by omega,?_⟩,rfl⟩,by omega⟩
  rw [e,v,z,zero_add,show q (86-h)=q (29-h)+1 by omega,mul,add_assoc]

theorem noMix (h : Ready d (a::b::c::l)) (p : Window d b.f 8) (q : Window d c.f 8) :
    Window d a.f 8 := by
  apply Classical.byContradiction
  intro no
  obtain ⟨x,y,s,u⟩ := h.downTwo no
  obtain ⟨i,j,t,v⟩ := fromWindow ((h.rows b (by simp)).zero h.inj) p
  obtain ⟨m,n,r,w⟩ := fromWindow ((h.rows c (by simp)).zero h.inj) q
  obtain ⟨k,z,f,e⟩ := plainFlow d (l:=l) (fun c m => h.rows c (by simp [m]))
  have cost := (Flow.cons s (Flow.cons t (Flow.cons r f))).stop h.ok (by omega)
  simp only [List.length_cons] at cost
  omega

#print axioms Ready.upTwo
#print axioms noMix

end Slope.Grid
