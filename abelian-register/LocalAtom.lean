import LocalChoice
namespace RegisterLimit.Readout
open RegisterLimit.Weighted
variable {s t u v : List Row} {f g : Row} {x y a d z : Int} {b c : Bool}
variable {n m k : Nat} {wide : Bool}


def Atom (z : Int) (b : Bool) (f : Row) :=
  ∃ i j : Nat, i≤255 ∧ j≤255 ∧ (f.m i-f.m j)%1024=z%1024 ∧ xor (f.bit i) (f.bit j)=b

def Delta (s : List Row) (d : Int) (b : Bool) :=
  ∃ x y a z u v, Run s x a u ∧ Run s y z v ∧ (a-z)%1024=d%1024 ∧ xor u v=b

theorem Atom.rev (h : Atom z b f) : Atom (-z) b f := by
  obtain ⟨i,j,l,m,q,c⟩ := h
  exact ⟨j,i,m,l,by omega,by rw [Bool.xor_comm,c]⟩

theorem Atom.delta (h : Atom z b f) : Delta [f] z b := by
  obtain ⟨i,j,l,m,q,c⟩ := h
  exact ⟨_,_,_,_,_,_,.cons i l .nil,.cons j m .nil,by simpa using q,by simpa using c⟩

theorem Delta.rev (h : Delta s d b) : Delta s (-d) b := by
  obtain ⟨x,y,a,z,u,v,l,r,q,c⟩ := h
  exact ⟨_,_,_,_,_,_,r,l,by omega,by rw [Bool.xor_comm,c]⟩

theorem Delta.add (h : Delta s d b) (e : Delta t a c) : Delta (s++t) (d+a) (xor b c) := by
  obtain ⟨x,y,z,w,u,v,l,r,q,rfl⟩ := h
  obtain ⟨X,Y,Z,W,U,V,L,R,Q,rfl⟩ := e
  exact ⟨_,_,_,_,_,_,join l L,join r R,by omega,
    by cases u <;> cases v <;> cases U <;> cases V <;> rfl⟩

theorem Delta.small (e : Delta t d false) (h : Aligned s wide) (p : Within t s)
    (l : t.length≤27) (v : 8 ∣ d) :
    -4*(t.length:Int)-10≤center10 d ∧ center10 d≤4*(t.length:Int)+10 := by
  obtain ⟨x,y,z,w,b,c,X,Y,q,r⟩ := e
  have eq : b=c := by revert r;cases b <;> cases c <;> decide
  subst c
  exact h.small p l X Y (by omega) q

def Low (r : Int) (b : Bool) (f : Row) := ∃ d, Atom d b f ∧ d%8=r

theorem oddAtom (h : Thin f) : ∃ d b, Atom d b f ∧ d%2=1 := by
  have sep (i j : Nat) (l : i≤255) (c : j+52≤i) : (f.m i-f.m j)%8≠0 := by
    obtain ⟨a,z,p,_,t⟩ := h
    intro e
    have := t i j l c
    rw [p _ 0 (by omega),z] at this
    contradiction
  apply Classical.byContradiction
  intro no
  have even (i : Nat) (l : i≤255) : (f.m i-f.m 0)%2=0 := by
    have ne : (f.m i-f.m 0)%2≠1 :=
      fun eq => no ⟨_,_,⟨i,0,l,by decide,rfl,rfl⟩,eq⟩
    omega
  have aux (i : Nat) (l : 52≤i) (u : i≤156) :
      (f.m i-f.m 0)%8=2 ∨ (f.m i-f.m 0)%8=6 := by
    have := even i (by omega)
    have := sep i 0 (by omega) (by omega)
    have := h.tail (i:=208) (j:=0) (by decide) (by decide)
    have := sep 208 i (by decide) (by omega)
    omega
  have := aux 52 (by decide) (by decide)
  have := aux 104 (by decide) (by decide)
  have := aux 156 (by decide) (by decide)
  have := sep 104 52 (by decide) (by decide)
  have := sep 156 52 (by decide) (by decide)
  have := sep 156 104 (by decide) (by decide)
  omega

theorem manyLow (h : Better s wide) : ∃ r b, r%2=1 ∧ Large s 55 (Low r b) := by
  have a := h.limit (Within.refl s)
  have w : Large s 218 Thin := Large.obtainMany (by have := h.size;omega)
  let A (r : Int) (f : Row) := Low r false f ∨ Low r true f
  have l : Large s 218 (fun f => A 1 f ∨ A 3 f) := by
    refine w.reduce (Nat.le_refl _) ?_
    intro f j
    obtain ⟨d,b,k,u⟩ := oddAtom j
    have v (r z : Int) (t : Atom z b f) (l : z%8=r) : A r f := by
      cases b
      · exact .inl ⟨_,t,l⟩
      · exact .inr ⟨_,t,l⟩
    rcases show d%8=1 ∨ (-d)%8=1 ∨ d%8=3 ∨ (-d)%8=3 by omega with q|q|q|q
    · exact .inl (v _ _ k q)
    · exact .inl (v _ _ k.rev q)
    · exact .inr (v _ _ k q)
    exact .inr (v _ _ k.rev q)
  have pick (r : Int) (l : Large s 109 (A r)) : ∃ b, Large s 55 (Low r b) := by
    rcases l.splitTwo (k:=55) (m:=55) (by decide) with k|k <;> exact ⟨_,k⟩
  rcases l.splitTwo (k:=109) (m:=109) (by decide) with v|v
  · obtain ⟨b,p⟩ := pick 1 v;exact ⟨1,b,by decide,p⟩
  obtain ⟨b,p⟩ := pick 3 v;exact ⟨3,b,by decide,p⟩


#print axioms manyLow
end RegisterLimit.Readout
