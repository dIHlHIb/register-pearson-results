import BinaryTransport
import LookupBridge
namespace RegisterLimit.Binary
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero cancel)
open Slope (mul mul_add cancelR)
variable {G : Type} [Group G] {S P : G → Prop} {g x y z : G} {a b n m i j : Nat}


open Weighted (bestSplitSharp tenOneExact)
variable {D : Nat}

/-- The unique winning isomorphism type among noncyclic groups with
    exactly 2048 elements, and a lower bound for every other type. -/
theorem elevenGap (size : sizeOfGroup G=2048) (nc : Noncyclic G)
    (h : Achieves G 256 255 D) :
    (Model (All G) (layout [10,1]) ∧ 6527≤D) ∨ 10792≤D := by
  obtain ⟨a,l,_,q,u,v,e,r⟩ := mainLane (n:=11) size (by decide)
  have bound : a≤10 := by
    have w := halfIndex e nc
    rw [size] at w
    apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    change 2^a≤1024;omega
  rcases bestSplitSharp q u v bound ((r.equivalent _ _ _).mp h) with ⟨rfl,rfl,k⟩|k
  · exact .inl ⟨r,k⟩
  exact .inr k

theorem exponentTen (size : sizeOfGroup G=2048) :
    Exponent G 1024 ↔ Model (All G) (layout [10,1]) := by
  constructor
  · intro p
    obtain ⟨a,l,_,q,u,v,e,r⟩ := mainLane (n:=11) size (by decide)
    have w := Nat.dvd_antisymm (e.2.2 _ p.2.1) (p.2.2 _ e.2.1)
    have z : a=10 := by
      apply Nat.le_antisymm
      · exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (Nat.le_of_eq w)
      exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (Nat.le_of_eq w.symm)
    have y : l=[1] := by
      match l with
      | [] => simp at q;omega
      | [j] => simp at q;congr 2;omega
      | i::j::t =>
        have := u i (by simp);have := u j (by simp)
        simp only [List.sum_cons] at q;omega
    rwa [z,y] at r
  intro r
  exact r.exponent (firstLane (a:=10) (L:=[1]) (by simp)).2

theorem elevenClass (size : sizeOfGroup G=2048) (nc : Noncyclic G) (small : D<10792) :
    Achieves G 256 255 D ↔ Exponent G 1024 ∧ 6527≤D := by
  constructor
  · intro h
    rcases elevenGap size nc h with ⟨r,k⟩|k
    · exact ⟨(exponentTen size).mpr r,k⟩
    omega
  rintro ⟨e,k⟩
  exact (((exponentTen size).mp e).equivalent _ _ _).mpr ((tenOneExact _).mpr k)

theorem noncyclicExact (D : Nat) :
    (∃ G : Type, ∃ g : Group G, g.elems.length=2048 ∧ @Noncyclic G g ∧ @Achieves G g 256 255 D)
      ↔ 6527≤D := by
  constructor
  · rintro ⟨G,g,l,nc,h⟩
    letI : Group G := g
    rcases elevenGap (G:=G) l nc h with u|u <;> omega
  intro h
  letI := (layout [10,1]).group
  have z : Shape [10,1] 2048 1024 := firstLane (a:=10) (L:=[1]) (by simp)
  exact ⟨_,_,z.1,killsProper (by decide : 0<1024) z.2.2.1
    (by change 1024<(layout [10,1]).group.elems.length;rw [z.1];decide),(tenOneExact _).mpr h⟩

#print axioms elevenGap
#print axioms exponentTen
#print axioms elevenClass

#print axioms noncyclicExact
end RegisterLimit.Binary
