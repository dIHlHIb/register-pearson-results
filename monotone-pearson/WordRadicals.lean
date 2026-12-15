import WordGroup
namespace TripleSearch

namespace OcticGroup

def tri (a b c : Point) := swap a b ∘ swap b c
def back (a b c : Point) := swap b c ∘ swap a b

theorem inverseTri (a b c : Point) :
    tri a b c ∘ back a b c=id ∧ back a b c ∘ tri a b c=id := by
  have assoc (f g h : Map8) : (f ∘ g) ∘ h=f ∘ g ∘ h := rfl
  have zig (x y : Point) (f : Map8) :
      swap x y ∘ swap x y ∘ f=f := by rw [←assoc,involution]; rfl
  unfold tri back
  constructor <;> rw [assoc,zig,involution]

def distinct (a b c : Point) := a≠b ∧ a≠c ∧ b≠c
def away (a b c d : Point) := d≠a ∧ d≠b ∧ d≠c

theorem extra (a b c : Point) :
    ∃ d e, away a b c d ∧ away a b c e ∧ d≠e := by
  have miss (a b c f : Point) : ∃ i, away a b c i ∧ i≠f := by
    have h (i : Point) (p : i≠a ∧ i≠b ∧ i≠c ∧ i≠f) :
        ∃ j, away a b c j ∧ j≠f := ⟨i,⟨p.1,p.2.1,p.2.2.1⟩,p.2.2.2⟩
    by_cases h0 : (0:Point)≠a ∧ 0≠b ∧ 0≠c ∧ 0≠f
    · exact h 0 h0
    by_cases h1 : (1:Point)≠a ∧ 1≠b ∧ 1≠c ∧ 1≠f
    · exact h 1 h1
    by_cases h2 : (2:Point)≠a ∧ 2≠b ∧ 2≠c ∧ 2≠f
    · exact h 2 h2
    by_cases h3 : (3:Point)≠a ∧ 3≠b ∧ 3≠c ∧ 3≠f
    · exact h 3 h3
    apply h 4
    simp only [Ne,Fin.ext_iff] at h0 h1 h2 h3 ⊢
    omega
  obtain ⟨d,p,_⟩ := miss a b c a
  obtain ⟨e,q,x⟩ := miss a b c d
  exact ⟨d,e,p,q,x.symm⟩

/-- A three-cycle is the commutator of two three-cycles. -/
theorem comm {a b c d e : Point} (h : distinct a b c)
    (p : away a b c d) (q : away a b c e) (z : d≠e) :
    tri a b c=tri a b d ∘ tri a c e ∘ back a b d ∘ back a c e := by
  obtain ⟨ab,ac,bc⟩ := h
  obtain ⟨da,db,dc⟩ := p
  obtain ⟨ea,eb,ec⟩ := q
  funext i
  by_cases ha : i=a <;> first | subst i | skip
  all_goals try by_cases hb : i=b
  all_goals try subst i
  all_goals try by_cases hc : i=c
  all_goals try subst i
  all_goals try by_cases hd : i=d
  all_goals try subst i
  all_goals try by_cases he : i=e
  all_goals try subst i
  all_goals simp_all [tri,back,swap,Ne.symm ab,Ne.symm ac,Ne.symm bc,Ne.symm da,
    Ne.symm db,Ne.symm dc,Ne.symm ea,Ne.symm eb,Ne.symm ec,Ne.symm z]

/-- Words at level n lie in the nth derived subgroup. We only need
the words themselves, with no products of independent commutators. -/
def level (G : Family) : Nat → Family
  | 0 => G
  | n+1 => fun w => ∃ s t u v : Map8,
      level G n s ∧ level G n t ∧ s ∘ u=id ∧ u ∘ s=id ∧
      t ∘ v=id ∧ v ∘ t=id ∧ w=s ∘ t ∘ u ∘ v

variable {G : Family}

theorem persist (g : Action G) (u : twothree G) (v : ∃ w, stabilizes G w)
    (n : Nat) {a b c : Point} (p : distinct a b c) :
    level G n (tri a b c) := by
  induction n generalizing a b c with
  | zero =>
    exact g.mult (allSwaps g u v a b p.1) (allSwaps g u v b c p.2.2)
  | succ n ih =>
    obtain ⟨d,e,x,y,z⟩ := extra a b c
    have r := inverseTri a b d
    have s := inverseTri a c e
    exact ⟨tri a b d,tri a c e,back a b d,back a c e,
      ih ⟨p.1,x.1.symm,x.2.1.symm⟩,ih ⟨p.2.1,y.1.symm,y.2.2.symm⟩,
      r.1,r.2,s.1,s.2,comm p x y z⟩

theorem nonsolvable (g : Action G) (u : twothree G) (v : ∃ w, stabilizes G w)
    (n : Nat) : ∃ w, level G n w ∧ w≠id := by
  refine ⟨tri 0 1 2,persist g u v n (by unfold distinct; decide),?_⟩
  intro h
  have e : tri 0 1 2 0 ≠ id 0 := by decide
  exact e (congrFun h 0)

#print axioms inverseTri
#print axioms comm
#print axioms persist
#print axioms nonsolvable
end OcticGroup
end TripleSearch
