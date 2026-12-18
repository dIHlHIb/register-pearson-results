import CutBank
namespace RegisterLimit.Readout.Cut
open RegisterLimit.Weighted RegisterLimit.Binary
variable {s t u v : List Row} {f g : Row} {x y a d z M w r : Int} {b c : Bool}
variable {n m k i j Q : Nat}

def Extra (f g : Row) :=
  Aligned52 f.m ∧ Aligned52 g.m ∧ Offer [f,g] (-6) false (-210) ∧
    Offer [f,g] 6 false 414 ∧ Offer [f,g] 8 false 510

theorem threeOffers (h : Aligned52 f.m) :
    ∃ b c d : Bool, Offer [f] (-3) b (-105) ∧ Offer [f] 3 c 207 ∧ Offer [f] 4 d 255 := by
  obtain ⟨_,v⟩ := deal h
  suffices ∃ b, Offer [f] (-3) b (-105) from ⟨_,_,_,this.choose_spec,v.three,v.four⟩
  obtain ⟨a,l,p⟩ := h
  rcases (Or.symm l) with rfl|rfl
  · have w := Delta.one f (i:=99) (j:=204) (by decide) (by decide)
    have z : f.m 99-f.m 204= -3 := by rw [p _ (by decide),p _ (by decide)];omega
    rw [z] at w
    exact ⟨_,_,w,by decide⟩
  have w := Delta.one f (i:=51) (j:=156) (by decide) (by decide)
  have z : f.m 51-f.m 156= -3 := by rw [p _ (by decide),p _ (by decide)];omega
  rw [z] at w
  exact ⟨_,_,w,by decide⟩

theorem extraPair (h : Large s n (fun f => Aligned52 f.m)) (l : 9≤n) :
    ∃ f g t, (f::g::t).Perm s ∧ Extra f g := by
  let A (i : Nat) (f : Row) := Aligned52 f.m ∧ ∃ b c d : Bool, b.toNat+2*c.toNat+4*d.toNat=i ∧
    Offer [f] (-3) b (-105) ∧ Offer [f] 3 c 207 ∧ Offer [f] 4 d 255
  have t : Large s n (fun f => ∃ i, i<8 ∧ A i f) := by
    apply h.reduce (Nat.le_refl _)
    intro f p
    obtain ⟨b,c,d,w⟩ := threeOffers p
    exact ⟨_,by cases b <;> cases c <;> cases d <;> decide,p,b,c,d,rfl,w⟩
  obtain ⟨i,_,u,⟨v,w⟩,m,b⟩ := chooseClass (m:=2) t (by omega)
  match u with
  | [f,g] =>
    obtain ⟨a,B,C,D,r,p,q,e⟩ := b f (by simp)
    obtain ⟨z,U,V,W,k,P,Q,E⟩ := b g (by simp)
    have J : B=U ∧ C=V ∧ D=W :=
      (show ∀ b c d u v w : Bool, b.toNat+2*c.toNat+4*d.toNat=u.toNat+2*v.toNat+4*w.toNat →
        b=u ∧ c=v ∧ d=w by decide) _ _ _ _ _ _ (r.trans k.symm)
    obtain ⟨rfl,rfl,rfl⟩ := J
    exact ⟨_,_,v,w,a,z,doubled p P,doubled q Q,doubled e E⟩
  | [] | [_] | _::_::_::_ => simp at m

inductive Bulk : List Row → Prop
  | nil : Bulk []
  | cons {f g s} (p : Extra f g) (q : Bulk s) : Bulk (f::g::s)

theorem surplus (h : Large s (2*n+8) (fun f => Aligned52 f.m)) :
    ∃ t u, (t++u).Perm s ∧ Bulk t ∧ t.length=2*n := by
  induction n generalizing s with
  | zero => exact ⟨[],s,List.Perm.refl _,.nil,rfl⟩
  | succ n ih =>
    obtain ⟨f,g,t,m,p⟩ := extraPair h (by omega)
    obtain ⟨a,b,r,k,l⟩ := ih (s:=t) (h.after (t:=[f,g]) (u:=t) m (by simp;omega))
    exact ⟨f::g::a,b,((r.cons g).cons f).trans m,.cons p k,by simp [l];omega⟩

#print axioms surplus
end RegisterLimit.Readout.Cut
