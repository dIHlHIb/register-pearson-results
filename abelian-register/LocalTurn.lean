import LocalShort
namespace RegisterLimit.Readout
open RegisterLimit.Weighted
variable {s t u v : List Row} {f g : Row} {x y a d z : Int} {b c : Bool}
variable {n m k : Nat} {wide : Bool}


variable {r : Int} {i j : Nat}
def biasStep (r : Int) (b : Bool) : Int := if b then r else 0
def turn (r : Int) (f : Row) : Row :=
  ⟨fun i => f.m i+biasStep r (f.bit i),f.bit⟩

theorem biasAdd (h : r%512=0) (b c : Bool) :
    (biasStep r b+biasStep r c)%1024=biasStep r (xor b c)%1024 := by
  cases b <;> cases c <;> simp [biasStep] <;> omega

theorem turnRun (h : r%512=0) (p : Run s x d b) :
    ∃ a, Run (s.map (turn r)) x a b ∧ a%1024=(d+biasStep r b)%1024 := by
  induction p with
  | nil => exact ⟨0,.nil,rfl⟩
  | @cons f s x z b i l _ ih =>
    obtain ⟨a,u,e⟩ := ih
    refine ⟨_,.cons i l u,?_⟩
    have := biasAdd h (f.bit i) b
    simp only [turn];omega

theorem unturn (h : r%512=0) (p : Run (s.map (turn r)) x d b) :
    ∃ a, Run s x a b ∧ a%1024=(d+biasStep r b)%1024 := by
  induction s generalizing x d b with
  | nil => cases p;exact ⟨0,.nil,rfl⟩
  | cons f s ih =>
    rw [List.map_cons] at p
    cases p with
    | @cons _ _ _ _ b i l v =>
      obtain ⟨a,u,e⟩ := ih v
      refine ⟨_,.cons i l u,?_⟩
      have := biasAdd h (f.bit i) b
      have y : (2*biasStep r (f.bit i))%1024=0 := by unfold biasStep;split <;> omega
      simp only [turn];omega

theorem Aligned.turn (h : Aligned s wide) (e : r%512=0) : Aligned (s.map (Readout.turn r)) wide := by
  have v : Better (s.map (Readout.turn r)) wide := by
    obtain ⟨dec,ok⟩ := h.fit
    refine ⟨by simpa using h.size,fun z u => dec ((z+biasStep r u)%1024) u,?_⟩
    intro x d c p
    obtain ⟨a,l,k⟩ := unturn e p
    have g := ok _ _ _ l
    rw [show a%1024=(d%1024+biasStep r c)%1024 by omega] at g
    exact g
  apply h.transport _ v
  rintro l d ⟨x,y,z,a,c,u,w,rfl,j⟩ m
  obtain ⟨A,p,k⟩ := turnRun e u
  obtain ⟨B,q,n⟩ := turnRun e w
  exact ⟨_,⟨_,_,_,_,_,p,q,rfl,by omega⟩,by omega⟩

def ArcBound (w : Int) (f : Row) :=
  ∀ i j : Nat, i≤255 → j≤255 → -512<center10 (f.m i-f.m j) ∧ center10 (f.m i-f.m j)≤w

theorem Framed.single (h : Framed s wide) (p : f∈s) (u : i≤255) (v : j≤255)
    (c : f.bit i=f.bit j) : -512<center10 (f.m i-f.m j) ∧ center10 (f.m i-f.m j)≤54 := by
  have z : Atom (f.m i-f.m j) false f := ⟨_,_,u,v,rfl,by simp [c]⟩
  have := h.short (Within.pick p) (by simp) z.delta;omega

theorem Framed.anchor (h : Framed s wide) (o : Atom d true f) (e : Within [f,g] s)
    (u : Atom a true g) : -54≤center10 (d+a) ∧ center10 (d+a)≤54 :=
  h.short e (by simp) (o.delta.add u.delta)

theorem Framed.narrow (h : Framed s wide) :
    ∃ t, Aligned t wide ∧ Large t 255 (ArcBound 54) ∧ (t=s ∨ ∃ r,t=s.map (turn r)) := by
  have n := h.size
  by_cases p : ∃ f∈s, ∃ d, Atom d true f
  · obtain ⟨f,m,d,k⟩ := p
    obtain ⟨t,q⟩ := Within.pick m
    have y : Within (f::t) s := ⟨[],by simpa using q⟩
    have l := q.length_eq
    simp only [List.length_append,List.length_cons,List.length_nil] at l
    let r := d-((d+256)%512-256)
    have R : r%512=0 := by unfold r;omega
    refine ⟨_,h.toAligned.turn R,⟨_,y.pop.map (turn r),by simp;omega,?_⟩,Or.inr ⟨_,rfl⟩⟩
    intro g e
    obtain ⟨g,z,rfl⟩ := List.mem_map.mp e
    intro i j u v
    by_cases b : g.bit i=g.bit j
    · have := h.single (y.pop.sub z) u v b
      simp only [turn,b]; unfold center10 at *;omega
    have a : Atom (g.m i-g.m j) true g := ⟨i,j,u,v,rfl,by revert b;cases g.bit i <;> cases g.bit j <;> decide⟩
    have s1 := h.anchor k (y.pair z) a
    have s2 := h.anchor k (y.pair z) a.rev
    simp only [turn]
    have w : (biasStep r (g.bit i)-biasStep r (g.bit j))%1024=r%1024 := by
      revert b;cases g.bit i <;> cases g.bit j <;> simp [biasStep] <;> omega
    unfold center10 at *;unfold r at *;omega
  have e : Large s 256 (ArcBound 54) := by
    refine ⟨s,Within.refl _,n,?_⟩
    intro f m i j u v
    apply h.single m u v
    apply Classical.byContradiction
    intro b
    exact p ⟨f,m,_,i,j,u,v,rfl,by revert b;cases f.bit i <;> cases f.bit j <;> decide⟩
  exact ⟨s,h.toAligned,e.reduce (by decide) (fun _ p => p),Or.inl rfl⟩


#print axioms Framed.narrow
end RegisterLimit.Readout
