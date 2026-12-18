import TinyRow
namespace RegisterLimit.Readout.Cut
open RegisterLimit.Weighted RegisterLimit.Binary
variable {s t u v : List Row} {f g : Row} {x y a d z M w r : Int} {b c : Bool}
variable {n m k i j Q : Nat}

def FourTag (f : Row) (a b c d : Bool) :=
  Offer [f] (-3) a (-105) ∧ Offer [f] 0 b 51 ∧ Offer [f] 1 c 103 ∧
  Offer [f] 4 d 255 ∧ Offer [f] 3 (xor d (xor b c)) 203

theorem fourTag (h : Sized f) (p : Still f) : ∃ a b c d, FourTag f a b c d := by
  obtain ⟨l,u⟩ := h.ends
  have a : (f.m 103=1 ∧ f.m 208=4 ∧ f.m 52=1) ∨ (f.m 152=3 ∧ f.m 203=3 ∧ f.m 47=0) := by
    obtain ⟨f,g,rfl⟩ := h
    unfold Still at p
    dsimp at *
    have := g.band (i:=47) (by decide)
    have := g.range (i:=47) (by decide)
    have := g.band (i:=52) (by decide)
    have := g.range (i:=52) (by decide)
    have := g.band (i:=103) (by decide)
    have := g.range (i:=103) (by decide)
    have := g.band (i:=152) (by decide)
    have := g.range (i:=152) (by decide)
    have := g.band (i:=203) (by decide)
    have := g.range (i:=203) (by decide)
    have := g.band (i:=208) (by decide)
    have := g.range (i:=208) (by decide)
    have := g.up (j:=100) (i:=152) (by decide) (by decide)
    omega
  rcases a with w|w
  · refine ⟨_,_,_,_,tag f (i:=103) (j:=208) (by decide) (by decide) (by omega) (by decide),tag f (i:=103) (j:=52) (by decide) (by decide) (by omega) (by decide),tag f (i:=103) (j:=0) (by decide) (by decide) (by omega) (by decide),tag f (i:=255) (j:=0) (by decide) (by decide) (by omega) (by decide),?_⟩
    rw [show xor (xor (f.bit 255) (f.bit 0)) (xor (xor (f.bit 103) (f.bit 52)) (xor (f.bit 103) (f.bit 0)))=xor (f.bit 255) (f.bit 52) by
      cases f.bit 255 <;> cases f.bit 0 <;> cases f.bit 103 <;> cases f.bit 52 <;> decide]
    exact tag f (i:=255) (j:=52) (by decide) (by decide) (by omega) (by decide)
  · refine ⟨_,_,_,_,tag f (i:=47) (j:=152) (by decide) (by decide) (by omega) (by decide),tag f (i:=203) (j:=152) (by decide) (by decide) (by omega) (by decide),tag f (i:=255) (j:=152) (by decide) (by decide) (by omega) (by decide),tag f (i:=255) (j:=0) (by decide) (by decide) (by omega) (by decide),?_⟩
    rw [show xor (xor (f.bit 255) (f.bit 0)) (xor (xor (f.bit 203) (f.bit 152)) (xor (f.bit 255) (f.bit 152)))=xor (f.bit 203) (f.bit 0) by
      cases f.bit 255 <;> cases f.bit 0 <;> cases f.bit 203 <;> cases f.bit 152 <;> decide]
    exact tag f (i:=203) (j:=0) (by decide) (by decide) (by omega) (by decide)

structure Twin (f g : Row) : Prop where
  left : Sized f
  right : Sized g
  neg : Offer [f,g] (-6) false (-210)
  zero : Offer [f,g] 0 false 102
  two : Offer [f,g] 2 false 206
  six : Offer [f,g] 6 false 406
  eight : Offer [f,g] 8 false 510
  odds : ∃ b, Offer [f,g] 1 b 154 ∧ Offer [f,g] 7 b 458

def GoodTag (f : Row) := Sized f ∧ Still f

theorem twinPair (h : Large s n GoodTag) (l : 17≤n) :
    ∃ f g t, (f::g::t).Perm s ∧ Twin f g := by
  let value (a b c d : Bool) := a.toNat+2*b.toNat+4*c.toNat+8*d.toNat
  let A (i : Nat) (f : Row) := Sized f ∧ ∃ a b c d, value a b c d=i ∧ FourTag f a b c d
  have t : Large s n (fun f => ∃ i, i<16 ∧ A i f) := by
    apply h.reduce (Nat.le_refl _)
    intro f p
    obtain ⟨a,b,c,d,w⟩ := fourTag p.1 p.2
    exact ⟨_,by cases a <;> cases b <;> cases c <;> cases d <;> decide,p.1,a,b,c,d,rfl,w⟩
  obtain ⟨i,_,u,⟨v,w⟩,m,b⟩ := chooseClass (m:=2) t (by omega)
  match u with
  | [f,g] =>
    obtain ⟨F,a,B,C,D,r,p,q,e,y,z⟩ := b f (by simp)
    obtain ⟨G,u,U,V,W,k,P,Q,E,Y,Z⟩ := b g (by simp)
    have J : a=u ∧ B=U ∧ C=V ∧ D=W :=
      (show ∀ a b c d h u v w : Bool, value a b c d=value h u v w →
        a=h ∧ b=u ∧ c=v ∧ d=w by decide) _ _ _ _ _ _ _ _ (r.trans k.symm)
    obtain ⟨rfl,rfl,rfl,rfl⟩ := J
    refine ⟨_,_,v,w,F,G,doubled p P,doubled q Q,doubled e E,doubled z Z,doubled y Y,_,q.add E,?_⟩
    simpa using y.add Z
  | [] | [_] | _::_::_::_ => simp at m

#print axioms twinPair
end RegisterLimit.Readout.Cut
