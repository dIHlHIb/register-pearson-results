import CutReturn
namespace RegisterLimit.Readout.Cut
open RegisterLimit.Weighted RegisterLimit.Binary
variable {s t u v : List Row} {f g : Row} {x y a d z M w r : Int} {b c : Bool}
variable {n m k i j Q : Nat}

theorem removeOdd (p : Delta t x d true) :
    ∃ (g : Row) (u : List Row) (i j : Nat) (y a : Int), (g::u).Perm t ∧ i≤255 ∧ j≤255 ∧
      Delta u y a false ∧ x=(i:Int)-j+y ∧ d=g.m i-g.m j+a ∧ xor (g.bit i) (g.bit j)=true := by
  induction t generalizing x d with
  | nil => have := p.zero; simp at this
  | cons f t ih =>
    obtain ⟨i,j,w,e,c,k,l,r,rfl,rfl,h⟩ := p.cons
    cases c
    · exact ⟨f,t,i,j,_,_,List.Perm.refl _,k,l,r,rfl,rfl,by simpa using h.symm⟩
    have q : xor (f.bit i) (f.bit j)=false := by revert h;cases f.bit i <;> cases f.bit j <;> decide
    obtain ⟨g,u,I,J,y,a,m,v,w,r,T,z,B⟩ := ih r
    have W := (Delta.one f k l).add r
    rw [q] at W
    exact ⟨g,f::u,I,J,_,_,(List.Perm.swap _ _ _).trans (m.cons f),v,w,W,by omega,by omega,B⟩

theorem smallStep (p : Setup M s) (m : f∈s.map (fold M s)) (l : i≤255) (v : j≤255) :
    -2*(s.length:Int)-20≤f.m i-f.m j ∧ f.m i-f.m j≤2*(s.length:Int)+20 := by
  obtain ⟨f,e,rfl⟩ := List.mem_map.mp m
  have := folded p e l;have := folded p e v;omega

def SafeRange (s : List Row) (x d : Int) :=
  -59*(s.length:Int)≤x-52*d ∧ x-52*d≤59*(s.length:Int)

theorem promote (p : Setup M s) (e : Within t (s.map (fold M s))) (q : Delta t x d false)
    (h : (-4*(s.length:Int)-40≤d ∧ d≤4*(s.length:Int)+40 ∧ -510≤x ∧ x≤510) ∨
      (-118*(s.length:Int)≤x-52*d ∧ x-52*d≤118*(s.length:Int))) :
    SafeRange s x d ∧ d<4*(s.length:Int) ∧ (-(s.length:Int)-510≤x → x-52*d+2≤51*(s.length:Int)) := by
  obtain ⟨a,r,b⟩ := returns p (q.pad e)
  obtain ⟨z,y,_,l,u,v,_,c⟩ := p.lift r
  have := p.big
  have E := unique (b.trans (congrDown y ⟨2,by have := p.even;omega⟩)) (by omega) (by omega)
  exact ⟨by unfold SafeRange;omega,by omega,fun k => by have := c k;omega⟩

theorem carry (p : Setup M s) (k : t.length≤n) (e : Within t (s.map (fold M s)))
    (q : Delta t x d false) : SafeRange s x d := by
  induction n generalizing t x d with
  | zero =>
    have h : t=[] := List.eq_nil_of_length_eq_zero (by omega)
    subst t;have := q.zero
    exact (promote p e q (.inl (by omega))).1
  | succ n ih =>
    cases t with
    | nil => have := q.zero;exact (promote p e q (.inl (by omega))).1
    | cons f t =>
      rw [List.length_cons] at k
      obtain ⟨i,j,y,a,b,l,v,h,rfl,rfl,P⟩ := q.cons
      have W := smallStep p (e.sub (show f∈f::t by simp)) l v
      have A := Delta.one f l v
      cases b
      · rw [Bool.xor_false] at P
        rw [←P] at A
        have U := (promote p (Within.pick (e.sub (List.mem_cons_self ..))) A (.inl (by omega))).1
        have V := ih (by omega) e.pop h
        unfold SafeRange at U V
        exact (promote p e q (.inr (by omega))).1
      obtain ⟨g,u,I,J,y',z,m,r,o,w,E⟩ : ∃ (g : Row) (u : List Row) (I J : Nat) (y' z : Int),
        (g::u).Perm t ∧ I≤255 ∧ J≤255 ∧ Delta u y' z false ∧ y=(I:Int)-J+y' ∧
          a=g.m I-g.m J+z ∧ xor (g.bit I) (g.bit J)=true := removeOdd h
      obtain ⟨Y,D,L⟩ := E
      have B : Within (g::u) (s.map (fold M s)) := Within.trans (t:=t) ⟨[],by simpa using m⟩ e.pop
      have S := smallStep p (B.sub (show g∈g::u by simp)) r o
      have T := A.add (Delta.one g r o)
      rw [L,←P] at T
      have K : Within (f::g::u) (s.map (fold M s)) :=
        Within.trans (t:=f::t) ⟨[],by simpa using m.cons f⟩ e
      have U := (promote p (K.pair (List.mem_cons_self ..)) T (.inl (by omega))).1
      have H := m.length_eq
      rw [List.length_cons] at H
      have V := ih (by omega) B.pop w
      unfold SafeRange at U V
      exact (promote p e q (.inr (by omega))).1

def Linear (s : List Row) :=
  ∀ {x d}, Delta s x d false → d<4*(s.length:Int) ∧ (-(s.length:Int)-510≤x → x-52*d+2≤51*(s.length:Int))

theorem linear (p : Setup M s) : Linear (s.map (fold M s)) := by
  intro x d q
  have R := carry p (Nat.le_refl _) (Within.refl _) q
  unfold SafeRange at R
  have l := (promote p (Within.refl _) q (.inr (by omega))).2
  rw [List.length_map]
  exact l

#print axioms linear
end RegisterLimit.Readout.Cut
