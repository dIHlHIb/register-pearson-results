import BinarySplit
namespace RegisterLimit.Binary
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero cancel)
open Slope (mul mul_add cancelR)
variable {G : Type} [Group G] {S P : G → Prop} {g x y z : G} {a b n m i j : Nat}


variable {L : List Nat} {D : Device}
open Weighted (Into transport)

theorem Model.both (h : Model (All G) D) :
    letI := D.group
    Into D.carrier G ∧ Into G D.carrier := by
  letI := D.group
  obtain ⟨f,A,I,_,U⟩ := h
  let g := fun x => Classical.choose (U x True.intro)
  have a (x) : f (g x)=x := Classical.choose_spec (U x True.intro)
  have z : f 0=0 := by
    have e := A 0 0
    rw [zero_add] at e
    exact cancel _ _ _ (e.symm.trans (rightZero _).symm)
  exact ⟨⟨f,g,z,A,fun x => I _ _ (a (f x))⟩,g,f,I _ _ ((a 0).trans z.symm),
    fun x y => I _ _ (by rw [a,A,a,a]),a⟩

theorem Model.equivalent (p : Model (All G) (layout L)) (t N D : Nat) :
    Achieves G t N D ↔ LaneWorks L t N D := by
  letI := (layout L).group
  exact ⟨transport p.both.2,transport p.both.1⟩

theorem killAlong {H : Type} [Group H] (p : Into G H) (l : Kills H m) : Kills G m := by
  obtain ⟨f,d,z,a,u⟩ := p
  intro x
  have h (n : Nat) : f (mul x n)=mul (f x) n := by
    induction n with
    | zero => exact z
    | succ n ih => rw [mul,mul,a,ih]
  rw [←u (mul x m),h,l,←z,u]

theorem Model.exponent (h : Model (All G) D) (p : @Exponent D.carrier D.group n) :
    Exponent G n := by
  letI := D.group
  exact ⟨p.1,killAlong h.both.2 p.2.1,
    fun _ v => p.2.2 _ (killAlong h.both.1 v)⟩

theorem mainLane (h : sizeOfGroup G=2^n) (p : 0<n) :
    ∃ b L, 0<b ∧ b+L.sum=n ∧ (∀ i∈L, 0<i) ∧ (∀ i∈L, i≤b) ∧
      Exponent G (2^b) ∧ Model (All G) (layout (b::L)) := by
  obtain ⟨l,q,u,d⟩ := binaryLayout h
  cases l with
  | nil => simp at q;omega
  | cons b l =>
    have w := u.2 b l rfl
    exact ⟨b,l,(u.1 _ (by simp)).1,by rw [List.sum_cons] at q;exact q,
      fun i j => (u.1 _ (by simp [j])).1,w,d.exponent (firstLane w).2,d⟩


#print axioms mainLane
end RegisterLimit.Binary
