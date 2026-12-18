import FiberGroups
namespace RegisterLimit.Binary
open UniqueSum UniqueSum.Group
open RegisterLower (Code msg)
open Counting (count)
open Weighted
variable {G H : Type} [Group G] [Group H] {B N D t k J b : Nat} {L : List Nat}

/-- Exact optimum over all noncyclic abelian groups of *exactly* eight
    states per row. Inputs are bytes. No restriction on the lookup tables. -/
theorem optimalDiameter (big : 8≤k) (B : Nat) :
    (∃ G : Type, ∃ g : Group G, g.elems.length=2^(k+3) ∧ @Noncyclic G g ∧
      @FiberBound G g (2^k) 255 B) ↔ 51*2^k≤B+2 := by
  have p := Nat.pow_le_pow_right (by decide : 0<2) big
  constructor
  · rintro ⟨G,g,l,nc,h⟩
    letI : Group G := g
    by_cases v : B+177<85*2^k
    · exact ((fiberClass (G:=G) l nc big v).mp h).2
    omega
  intro h
  letI := (layout [k+2,1]).group
  have z : Shape [k+2,1] (2^(k+3)) (2^(k+2)) := firstLane (a:=k+2) (L:=[1]) (by simp)
  refine ⟨_,_,z.1,killsProper (Nat.two_pow_pos _) z.2.2.1 ?_,(laneDiameterExact big).mpr h⟩
  change 2^(k+2)<(layout [k+2,1]).group.elems.length
  rw [z.1]
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mpr (by omega)

theorem optimalError (big : 8≤k) (D : Nat) :
    (∃ G : Type, ∃ g : Group G, g.elems.length=2^(k+3) ∧ @Noncyclic G g ∧
      @Achieves G g (2^k) 255 D) ↔ 51*2^k≤2*D+2 := by
  simp only [←fiberEven,optimalDiameter big]

/-- Every such code has a common-message pair witnessing the lower bound. -/
theorem worstCollision (size : sizeOfGroup G=2^(k+3)) (nc : Noncyclic G)
    (big : 8≤k) (e : Code G) :
    ∃ x y, RegisterLower.Fits (2^k) 255 x ∧ RegisterLower.Fits (2^k) 255 y ∧
      msg (2^k) e x=msg (2^k) e y ∧ count (2^k) y+51*2^k≤count (2^k) x+2 := by
  apply Classical.byContradiction;intro no
  have p := Nat.pow_le_pow_right (by decide : 0<2) big
  have q : FiberBound G (2^k) 255 (51*2^k-3) := by
    refine ⟨e,?_⟩
    intro x y l r h
    have : ¬count (2^k) y+51*2^k≤count (2^k) x+2 :=
      fun v => no ⟨x,y,l,r,h,v⟩
    omega
  have := (optimalDiameter big _).mp ⟨G,_,size,nc,q⟩
  omega

#print axioms optimalDiameter
#print axioms optimalError

#print axioms worstCollision
end RegisterLimit.Binary
