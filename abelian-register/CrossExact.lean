import CrossNeed
namespace Slope.Grid
open UniqueSum UniqueSum.Group Reserve
open RegisterLower (rightZero cancel)
variable {G : Type} [Group G] {d : G} {a c : Row G} {l b g r t s : List (Row G)}
  {i j k n m u v x y p w D : Nat}
variable {f : Nat → Nat}

open Counting RegisterLower
variable {e : Code G}

theorem crossSufficient (size : (Group.elems (G:=G)).length=63*k+1)
    (bill : 2*D=248*k) (p : CrossCode k e) : ∃ dec, Register.Works (8*k) 255 D e dec := by
  rcases p with ⟨d,h,gen,small,form,space⟩|⟨d,ρ,c,gen,lo,hi,budget,rows⟩
  · exact phaseSufficient (by decide) (by omega) small form gen space
  let t := 8*k
  change count t c=63*k at budget
  change ∃ dec, Register.Works t 255 D e dec
  have all (i : Nat) : ∃ (h : Nat) (q : Nat → Nat), i<t →
      ∀ x, x≤255 → q x≤c i ∧ (ρ+1)*q x≤x+h ∧ x+h+(248-8*ρ)*c i≤(ρ+1)*q x+(ρ+8*(248-8*ρ)) ∧
        e i x=mul d (q x)+e i 0 := by
    by_cases hi : i<t
    · obtain ⟨h,q,_,p⟩ := rows i hi
      exact ⟨h,q,fun _ => by simpa only [Nat.add_assoc] using p⟩
    exact ⟨0,fun _ => 0,fun z => (hi z).elim⟩
  let h := fun i => Classical.choose (all i)
  let f := fun i => Classical.choose (Classical.choose_spec (all i))
  have word (i : Nat) (hi : i<t) (x : Nat) (hx : x≤255) :
      f i x≤c i ∧ (ρ+1)*f i x≤x+h i ∧ x+h i+(248-8*ρ)*c i≤(ρ+1)*f i x+(ρ+8*(248-8*ρ)) ∧
      e i x=mul d (f i x)+e i 0 :=
    Classical.choose_spec (Classical.choose_spec (all i)) hi x hx
  let o := msg t e (fun _ => 0)
  let inv := fun x => Classical.choose (gen x)
  have invert (k : Nat) (lt : k < (Group.elems (G:=G)).length) :
      inv (delta (mul d k+o) o)=k := by
    have sub : delta (mul d k+o) o=mul d k := (delta_eq _ _ _).mpr rfl
    rw [sub]
    have spec : inv (mul d k) < (Group.elems (G:=G)).length ∧ mul d k=mul d (inv (mul d k)) :=
      Classical.choose_spec (gen (mul d k))
    apply Nat.le_antisymm
    · exact Nat.le_of_not_gt (fun big => generatesDistinct gen _ _ big spec.1 spec.2)
    · exact Nat.le_of_not_gt (fun big => generatesDistinct gen _ _ big lt spec.2.symm)
  refine ⟨fun y => (ρ+1)*inv (delta y o)+D-count t h,?_⟩
  intro x fit
  let q := fun i => f i (x i)
  have low : count t q < (Group.elems (G:=G)).length := by
    have := Counting.mono t q c (fun i hi => (word i hi _ (fit i hi)).1)
    omega
  have code : msg t e x=mul d (count t q)+o :=
    phaseSum t e d x q (fun i hi => (word i hi _ (fit i hi)).2.2.2)
  have lower := Counting.mono t (fun i => (ρ+1)*q i) (fun i => x i+h i)
    (fun i hi => (word i hi _ (fit i hi)).2.1)
  have upper := Counting.mono t (fun i => x i+h i+(248-8*ρ)*c i) (fun i => (ρ+1)*q i+(ρ+8*(248-8*ρ)))
    (fun i hi => (word i hi _ (fit i hi)).2.2.1)
  rw [Counting.scale,Counting.add] at lower
  rw [Counting.add,Counting.add,Counting.scale,Counting.add,Counting.scale,Counting.const] at upper
  dsimp only
  rw [code,invert _ low]
  rcases rates lo hi with rfl|rfl|rfl <;> omega

theorem crossClassification (many : 14≤k) (size : (Group.elems (G:=G)).length=63*k+1) :
    (∃ dec, Register.Works (8*k) 255 (124*k) e dec) ↔ CrossCode k e := by
  constructor
  · rintro ⟨dec,w⟩
    exact crossNecessary w many size (by omega)
  exact crossSufficient size (by omega)

theorem crossByte (size : (Group.elems (G:=G)).length=2017) :
    (∃ dec, Register.Works 256 255 3968 e dec) ↔ CrossCode 32 e :=
  crossClassification (k:=32) (by decide) (by omega)

#print axioms crossSufficient
#print axioms crossClassification
#print axioms crossByte

end Slope.Grid
