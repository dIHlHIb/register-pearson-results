import BinaryTransport
namespace RegisterLimit.Binary
open UniqueSum UniqueSum.Group
open RegisterLower (Code msg)
open Counting (count)
open Weighted
variable {G H : Type} [Group G] [Group H] {B N D t k J b : Nat} {L : List Nat}

/-- Existence of a code with ordinary sum diameter at most B on every
    message. This property does not involve a decoder. -/
def FiberBound (G : Type) [Group G] (t N B : Nat) : Prop :=
  ∃ e : Code G, ∀ x y, RegisterLower.Fits t N x → RegisterLower.Fits t N y →
    msg t e x=msg t e y → count t x≤count t y+B

theorem FiberBound.move (p : Into G H) (q : FiberBound G t N B) : FiberBound H t N B := by
  obtain ⟨f,d,z,a,u⟩ := p
  obtain ⟨e,w⟩ := q
  let enc : Code H := fun i x => f (e i x)
  have eq (x) (r : Nat) : msg r enc x=f (msg r e x) := by
    induction r with
    | zero => exact z.symm
    | succ r ih =>
      change f (e r (x r))+msg r enc x=f (e r (x r)+msg r e x)
      rw [ih,a]
  refine ⟨enc,?_⟩
  intro x y l r h
  apply w x y l r
  rw [←u (msg t e x),←u (msg t e y),←eq,←eq,h]

theorem fiberOfWorks (q : Achieves G t N D) (d : 2*D≤B) : FiberBound G t N B := by
  obtain ⟨e,p,w⟩ := q
  refine ⟨e,?_⟩
  intro x y m n h
  have u := w _ m
  have := w _ n
  rw [h] at u;omega

theorem FiberBound.decode (q : FiberBound G t N B) (d : B≤2*D) : Achieves G t N D := by
  classical
  obtain ⟨e,w⟩ := q
  let P (z : G) (j : Nat) := ∃ x, RegisterLower.Fits t N x ∧ msg t e x=z ∧ count t x=j
  have mid (z : G) : ∃ v, ∀ x, RegisterLower.Fits t N x → msg t e x=z →
      count t x≤v+D ∧ v≤count t x+D := by
    by_cases h : ∃ j, P z j
    · obtain ⟨j,h⟩ := h
      obtain ⟨i,⟨y,n,m,rfl⟩,p⟩ := RegisterLower.least _ j h
      refine ⟨count t y+D,?_⟩
      intro x v l
      have := w _ _ v n (l.trans m.symm)
      have := p (count t x) ⟨x,v,l,rfl⟩
      omega
    exact ⟨0,fun x v l => False.elim (h ⟨_,x,v,l,rfl⟩)⟩
  exact ⟨e,fun z => Classical.choose (mid z),fun x p => Classical.choose_spec (mid _) x p rfl⟩

theorem fiberEven : FiberBound G t N (2*D) ↔ Achieves G t N D :=
  ⟨fun p => p.decode (Nat.le_refl _),fun p => fiberOfWorks p (Nat.le_refl _)⟩

#print axioms fiberEven
end RegisterLimit.Binary
