import Routing
namespace GridCost
variable {w : Nat} [NeZero w] {s : List (Gate w)} {g : Gate w}
variable {A B t i j k a b u v : Nat}
variable {E : Nat → Nat → Prop}

def val (b : Bool) := if b then 1 else 0

def Label (A B : Nat) (E : Nat → Nat → Prop) (t : Nat) (q : Fin w) (x : Nat) :=
  ∃ i, live A B E t i ∧ code A B E t i=q.val ∧ Carries A B E t i x

theorem dest (h : Diagram w A B E) (u : t+1≤A+B) (q : Fin w) (b : Bool) :
    ∃ r : Fin w, ∀ x, x≤t → Label A B E t q x →
      Label A B E (t+1) r (x+val b) := by
  by_cases act : ∃ i, live A B E t i ∧ code A B E t i=q.val
  · obtain ⟨i,p,e⟩ := act
    obtain ⟨j,l,f⟩ := route h p u (val b) (by cases b <;> decide)
    refine ⟨⟨_,codeLt h u l⟩,?_⟩
    rintro x a ⟨k,v,d,z⟩
    have := codeInj v p (d.trans e.symm)
    subst k
    exact ⟨_,l,rfl,f _ a z⟩
  refine ⟨0,?_⟩
  rintro _ _ ⟨_,p,e,_⟩
  exact (act ⟨_,p,e⟩).elim

#print axioms dest

end GridCost
