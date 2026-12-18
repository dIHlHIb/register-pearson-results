import TopTags
namespace RegisterLimit.Readout
open RegisterLimit.Weighted
variable {s t u v : List Row} {f g : Row} {x y a d z : Int} {b c : Bool}
variable {n m k : Nat}


theorem topFill (o : ∀ f∈s, Ordered f) (l : 0≤d) (v : d≤s.length) :
    ∃ b, Bid s (4*(s.length:Int)-d) b (255*(s.length:Int)-103*d) := by
  induction s generalizing d with
  | nil =>
    simp at v;rw [show d=0 by omega]
    exact ⟨_,Bid.nil⟩
  | cons f s ih =>
    have h := o f (by simp)
    rw [List.length_cons] at v ⊢
    by_cases a : d=0
    · obtain ⟨c,t⟩ := ih (fun _ m => o _ (by simp [m])) (d:=d) l (by omega)
      have := h.top.add t
      rw [show 4+(4*(s.length:Int)-d)=4*((s.length+1:Nat):Int)-d by omega] at this
      exact ⟨_,this.down (by omega)⟩
    obtain ⟨c,t⟩ := ih (fun _ m => o _ (by simp [m])) (d:=d-1) (by omega) (by omega)
    obtain ⟨x,p⟩ := h.trimOne
    unfold Trim at p
    have z := p.add t
    rw [show 4-1+(4*(s.length:Int)-(d-1))=4*((s.length+1:Nat):Int)-d by omega] at z
    exact ⟨_,z.down (by omega)⟩

theorem topRoom (l : s.length=136) (o : ∀ f∈s, Ordered f)
    (n : ∀ b, ¬Large s 129 (Regular b)) (u : 512≤d) (v : d≤542) :
    Both s d 30000 := by
  obtain ⟨t,r,p,e,h⟩ := topPick l o n
  obtain ⟨b,k⟩ := topFill (s:=r) (d:=542-d)
    (fun f m => o f (p.mem_iff.mp (List.mem_append.mpr (.inr m)))) (by omega) (by omega)
  have a := (h.add k).perm p
  rw [show 10+(4*(r.length:Int)-(542-d))=d by omega] at a
  exact fun c => (a c).down (by omega)

def Mixed (s : List Row) := ∃ t u, s=t++u ∧ t.length=3 ∧ u.length=133 ∧ Toggle t ∧
  (∀ f∈s, Ordered f) ∧ (∀ b, ¬Large s 129 (Regular b))

theorem mixedPick (l : s.length=136) (o : ∀ f∈s, Ordered f)
    (n : ∀ b, ¬Large s 129 (Regular b)) : ∃ t, t.Perm s ∧ Mixed t := by
  have q : Large s 136 (fun f => Forward false f ∨ Forward true f) :=
    ⟨s,Within.refl _,l,fun f m => (o f m).forward⟩
  have ex : ∃ b, Large s 68 (Forward b) := by
    rcases q.splitTwo (k:=68) (m:=68) (by decide) with r|r <;> exact ⟨_,r⟩
  obtain ⟨b,v⟩ := ex
  have p : ∃ f∈s, Extra b f := by
    apply Classical.byContradiction;intro no
    apply n b
    have aux : Large s 136 (Regular b) :=
      ⟨s,Within.refl _,l,fun f m => ((o f m).split b).resolve_right (fun bad => no ⟨f,m,bad⟩)⟩
    exact aux.reduce (by decide) (fun _ p => p)
  obtain ⟨f,m,k⟩ := p
  obtain ⟨u,⟨r,a⟩,e,w⟩ := v.neighbor (m:=2) (Within.pick m) (by simp)
  match u with
  | [g,j] =>
    have t : Toggle [f,g,j] := toggleThree k (w g (by simp)) (w j (by simp))
    have P : ([f,g,j]++r).Perm s := a
    have L := P.length_eq
    simp at L
    exact ⟨_,P,[f,g,j],r,rfl,rfl,by omega,t,
      fun _ m => o _ (P.mem_iff.mp m),fun b u => n b (u.perm P.symm)⟩
  | [] | [_] | _::_::_::_ => simp at e

theorem structureCases (h : Aligned s) (w : Large s 190 Ordered) :
    (∃ u v, Better (u++v) ∧ u.length=128 ∧ v.length=128 ∧ Stack u false) ∨
    (∃ u v, Better (u++v) ∧ Mixed u ∧ v.length=120) := by
  by_cases m : ∃ b, Large s 129 (Regular b)
  · obtain ⟨b,p⟩ := m;exact .inl (pureCase h.toBetter p)
  obtain ⟨t,⟨v,a⟩,l,o⟩ := w.reduce (k:=136) (by decide) (fun _ p => p)
  obtain ⟨r,p,k⟩ := mixedPick l o (fun b q => by
    obtain ⟨t',u,x,y⟩ := q
    exact m ⟨b,t',u.trans ⟨_,a⟩,x,y⟩)
  have e := a.length_eq;rw [List.length_append,h.size] at e
  exact .inr ⟨_,_,h.toBetter.reorder ((p.append_right v).trans a),k,by omega⟩


#print axioms structureCases
end RegisterLimit.Readout
