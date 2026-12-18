import LocalTrace
namespace RegisterLimit.Readout
open RegisterLimit.Weighted
variable {s t u v : List Row} {f g : Row} {x y a d z : Int} {b c : Bool}
variable {n m k : Nat} {wide : Bool}


theorem Within.size (p : Within t s) : t.length≤s.length := by
  obtain ⟨u,v⟩ := p
  have := v.length_eq;rw [List.length_append] at this;omega

theorem Aligned.compress (h : Aligned s wide) (p : Within t s) (e : t.length≤26)
    (q : Traced t d false) (r : 8∣d) (l : d≤884) : d≤4*(t.length:Int)+10 := by
  have := q.1.small h p (by omega) r
  have := q.2.1
  unfold center10 at *;omega

theorem Aligned.restrictWide {t : List Row} (h : Aligned s wide) (p : Within t s) (e : t.length≤26)
    (all : ∀ f∈t, Wide f) :
    ∃ u d, Within u t ∧ t.length≤u.length+15 ∧ Traced u d false ∧
      8∣d ∧ d≤4*(u.length:Int)+10 := by
  by_cases l : t.length≤15
  · exact ⟨[],0,⟨t,List.Perm.refl _⟩,by simpa using l,⟨⟨_,_,_,_,_,_,.nil,.nil,rfl,rfl⟩,by simp⟩,
      by decide,by simp⟩
  obtain ⟨v,w,m,r⟩ := (Within.refl t).select (n:=16) (by omega)
  obtain ⟨u,d,g,k,z,b⟩ := circuit16 (s:=v) (fun f j => all _ (r f j)) (by omega)
  have L := g.size
  have j := h.compress ((g.trans w).trans p) (by omega) z b (by have := z.2.2;omega)
  have one := z.2.1
  obtain ⟨v,a⟩ := g.trans w
  have n := a.length_eq
  rw [List.length_append] at n
  have y : Within v t := ⟨u,List.perm_append_comm.trans a⟩
  obtain ⟨i,x,o,t',z',b',j'⟩ := h.restrictWide (y.trans p) (by omega) (fun f j => all _ (y.sub j))
  have o' := o.size
  have W : Within (u++i) t := by
    obtain ⟨v',m'⟩ := o
    exact ⟨_,by rw [List.append_assoc];exact (m'.append_left _).trans a⟩
  have Z : Traced (u++i) (d+x) false := by
    refine ⟨z.1.add z'.1,?_⟩
    have := z.2.2;have := z'.2
    rw [List.length_append];omega
  exact ⟨_,_,W,by rw [List.length_append];omega,Z,by omega,
    h.compress (W.trans p) (by rw [List.length_append];omega) Z (by omega) (by omega)⟩
termination_by t.length
decreasing_by simp only [List.length_append] at *;omega

variable {P Q : Row → Prop}

theorem Large.refine (h : Large s n P) (cut : ¬Large s m (fun f => P f ∧ ¬Q f))
    (l : k+m≤n+1) : Large s k (fun f => P f ∧ Q f) := by
  have u : Large s n (fun f => (P f ∧ Q f) ∨ (P f ∧ ¬Q f)) := by
    refine h.reduce (Nat.le_refl _) ?_
    intro f a
    by_cases b : Q f
    · exact .inl ⟨a,b⟩
    exact .inr ⟨a,b⟩
  exact (u.splitTwo l).resolve_right cut

theorem Aligned.four (h : Aligned s wide) (u : Large s 255 (ArcBound 54)) :
    Large s 230 (ArcBound 4) := by
  suffices a : ¬Large s 26 (fun f => ArcBound 54 f ∧ ¬ArcBound 4 f) by
    exact (u.refine a (k:=230) (by decide)).reduce (Nat.le_refl _) (fun _ p => p.2)
  rintro ⟨t,p,e,y⟩
  have all (f) (m : f∈t) : Wide f := by
    obtain ⟨small,no⟩ := y f m
    apply Classical.byContradiction
    intro stop
    apply no
    intro i j l v
    have := small i j l v
    refine ⟨this.1,?_⟩
    apply Int.le_of_not_gt;intro a
    exact stop ⟨center10 (f.m i-f.m j),_,⟨i,j,l,v,by unfold center10;omega,rfl⟩,by omega,this.2⟩
  obtain ⟨v,d,_,l,q,_,y⟩ := h.restrictWide p (by omega) all
  have := q.2.1;omega


#print axioms Aligned.four
end RegisterLimit.Readout
