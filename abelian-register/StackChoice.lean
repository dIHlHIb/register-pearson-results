import StackReach
namespace RegisterLimit.Readout
open RegisterLimit.Weighted
variable {s t u v : List Row} {f g : Row} {x y a d z : Int} {b c : Bool}
variable {n m k : Nat}


theorem stockPair (h : ∀ f∈s, ∃ b, Stock f b) (l : 3≤s.length) :
    ∃ f g b t, Stock f b ∧ Stock g b ∧ (f::g::t).Perm s := by
  match s with
  | [] | [_] | [_,_] => simp at l
  | f::g::j::v =>
    obtain ⟨a,F⟩ := h f (by simp)
    obtain ⟨b,G⟩ := h g (by simp)
    obtain ⟨c,J⟩ := h j (by simp)
    by_cases e : a=b
    · subst a;exact ⟨_,_,_,_,F,G,List.Perm.refl _⟩
    by_cases q : a=c
    · subst a;exact ⟨_,_,_,g::v,F,J,(List.Perm.swap _ _ _).cons _⟩
    have o : b=c := by revert q e;cases a <;> cases b <;> cases c <;> decide
    subst b
    exact ⟨_,_,_,f::v,G,J,List.perm_middle (l₁:=[g,j])⟩

theorem stockEven (h : ∀ f∈s, ∃ b, Stock f b) (l : 2*n+1≤s.length) :
    ∃ t, Within t s ∧ t.length=2*n ∧ Stack t false := by
  induction n generalizing s with
  | zero => exact ⟨[],⟨s,List.Perm.refl _⟩,rfl,.nil⟩
  | succ n ih =>
    obtain ⟨f,g,b,t,a,c,p⟩ := stockPair h (by omega)
    have L := p.length_eq
    simp only [List.length_cons] at L
    obtain ⟨u,⟨v,w⟩,e,d⟩ := ih (s:=t) (fun i m => h i (p.mem_iff.mp (by simp [m]))) (by omega)
    refine ⟨f::g::u,⟨v,((w.cons g).cons f).trans p⟩,by simp;omega,?_⟩
    simpa using Stack.cons a (Stack.cons c d)

theorem pureCase (h : Better s) (p : Large s 129 (Regular c)) :
    ∃ u v, Better (u++v) ∧ u.length=128 ∧ v.length=128 ∧ Stack u false := by
  have e : Better (s.map (shear c)) := by
    obtain ⟨dec,ok⟩ := h.fit
    refine ⟨by simpa using h.size,fun z u => dec z (xor u (wire c z)),?_⟩
    intro x d a v
    dsimp only
    rw [show wire c (d%1024)=wire c d by unfold wire;rw [show (d%1024)%2=d%2 by omega]]
    exact ok _ _ _ (shearBack c v)
  obtain ⟨t,w,l,q⟩ := p.map (Q:=fun f => ∃ b, Stock f b) (shear c) (fun _ k => k)
  obtain ⟨u,a,r,k⟩ := stockEven q (n:=64) (by omega)
  obtain ⟨v,x⟩ := a.trans w
  have := (e.reorder x).size
  rw [List.length_append] at this
  exact ⟨_,_,e.reorder x,r,by omega,k⟩

def Toggle (s : List Row) := ∀ b, Bid s 0 b 151

theorem toggleThree {j : Row} (h : Extra b f) (p : Forward b g) (q : Forward b j) :
    Toggle [f,g,j] := by
  obtain ⟨c,t,m⟩ := h
  obtain ⟨a,r,u⟩ := p
  obtain ⟨z,w,v⟩ := q
  unfold Chosen at t r w
  intro l
  by_cases e : l=xor c (xor a z)
  · rw [e];exact (t.add (r.add w)).down (by decide)
  rw [altBit e]
  rcases m with k|k|k
  · have s := k.add (r.add w)
    rw [show xor (!c) (xor a z)=(!(xor c (xor a z))) by cases c <;> cases a <;> cases z <;> rfl] at s
    exact s
  · have s := k.add (u.add w)
    rw [show xor (!(xor c b)) (xor (xor a b) z)=(!(xor c (xor a z))) by
      cases b <;> cases c <;> cases a <;> cases z <;> rfl] at s
    exact s
  have s := k.add (u.add v)
  rw [show xor (!c) (xor (xor a b) (xor z b))=(!(xor c (xor a z))) by
      cases b <;> cases c <;> cases a <;> cases z <;> rfl] at s
  exact s.down (by decide)


#print axioms toggleThree
end RegisterLimit.Readout
