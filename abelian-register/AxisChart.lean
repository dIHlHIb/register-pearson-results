import AxisPack
namespace RegisterLimit
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero cancel)
open Slope (mul mul_add cancelR delta delta_spec delta_eq)
variable {G : Type} [Group G] {S : G → Prop} {u j k : Nat} {g x y : G}
variable {l : List G}
namespace Net
variable (p : Net S g u l)
include p

theorem reduce {z : Int} (r : Ball S j x) (hy : y∈l) (e : x=y+shift g z)
    (le : z.natAbs≤12*u) : z.natAbs≤j+u := by
  apply p.axis.2 _ le
  have c := r.add ((p.fit _ hy).neg p.sym)
  rwa [e,add_comm y,add_assoc,opposite,rightZero] at c

theorem extend (r : Ball S j x) (hj : j≤3*u) :
    ∃ y∈l, ∃ z : Int, z.natAbs≤j+u ∧ x=y+shift g z := by
  induction r with
  | zero => exact ⟨0,p.base,0,by simp,by rw [shift0,rightZero]⟩
  | @cons n a b h _ ih =>
    obtain ⟨y,hy,z,hz,e⟩ := ih (by omega)
    obtain ⟨w,hw,t,ht,f⟩ := p.close _ hy _ h
    have := p.reduce (Ball.add (Ball.single h) (p.fit _ hy)) hw f ht
    refine ⟨_,hw,t+z,?_,?_⟩
    · apply p.reduce (Ball.cons h ‹Ball S n b›) hw _ (by omega)
      rw [e,←add_assoc,f,add_assoc,shiftAdd]
    rw [e,←add_assoc,f,add_assoc,shiftAdd]

omit p in
noncomputable def entry (g : G) (l : List G) (u : Nat) (x r : G) : G × Int := by
  classical
  exact if h : ∃ e : G × Int, e.1∈l ∧ e.2.natAbs≤3*u ∧ x+r=e.1+shift g e.2
    then h.choose else (0,0)
omit p in
noncomputable def dest (g : G) (l : List G) (u : Nat) (x r : G) := (entry g l u x r).1
omit p in
noncomputable def num (g : G) (l : List G) (u : Nat) (x r : G) := (entry g l u x r).2
local notation "P" => dest g l u
local notation "D" => num g l u

theorem entrySpec (r : Ball S u x) (hy : y∈l) :
    P x y ∈ l ∧ (D x y).natAbs≤3*u ∧ x+y=P x y+shift g (D x y) := by
  obtain ⟨w,hw,z,hz,e⟩ := p.extend (r.add (p.fit _ hy)) (by omega)
  have h : ∃ a : G × Int, a.1∈l ∧ a.2.natAbs≤3*u ∧ x+y=a.1+shift g a.2 :=
    ⟨(w,z),hw,by dsimp; omega,e⟩
  unfold dest num entry
  rw [dif_pos h]
  exact h.choose_spec

theorem back (r : Ball S u x) (hy : y∈l) : P (-x) (P x y)=y := by
  obtain ⟨hy',a,e⟩ := p.entrySpec r hy
  obtain ⟨hw,b,f⟩ := p.entrySpec (r.neg p.sym) hy'
  have h : P (-x) (P x y)+shift g (D (-x) (P x y)+D x y)=y+shift g 0 := by
    rw [shiftAdd,←add_assoc,←f,add_assoc,←e,←add_assoc,neg_add,zero_add,shift0,rightZero]
  exact (separate p.axis p.sep hw hy (by omega) h).1
end Net
#print axioms Net.extend
end RegisterLimit
