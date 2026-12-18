import BinaryProject
namespace RegisterLimit.Binary
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero cancel)
open Slope (mul mul_add cancelR)
variable {G : Type} [Group G] {S P : G → Prop} {g x y z : G} {a b n m i j : Nat}


/-- An additive parametrization of a subgroup, by all coordinates of
    a specified layout. -/
def Model (S : G → Prop) (D : Device) :=
  letI := D.group
  ∃ f : D.carrier → G, (∀ x y, f (x+y)=f x+f y) ∧
    (∀ x y, f x=f y → x=y) ∧ (∀ x, S (f x)) ∧ ∀ x, S x → ∃ y, f y=x

theorem emptyModel (s : Sub S) (h : ∀ x, S x → x=0) : Model S (layout []) := by
  refine ⟨fun _ => 0,fun _ _ => (zero_add _).symm,?_,fun _ => s.zero,fun x m => ?_⟩
  · intro x y _
    change Fin 1 at x y
    apply Fin.ext;omega
  exact ⟨(0:Fin 1),(h x m).symm⟩

def ker (S : G → Prop) (r : G → G) := fun x => S x ∧ r x=0
variable {r : G → G} {T : List Nat}

theorem Projects.kernel (s : Sub S) (h : Projects S g S r) : Sub (ker S r) := by
  refine ⟨⟨s.zero,h.zero⟩,?_⟩
  intro x y a b
  exact ⟨s.add a.1 b.1,by rw [h.add _ _ a.1 b.1,a.2,b.2,zero_add]⟩

theorem mulMod (p : Period g n) (i : Nat) : mul g (i%n)=mul g i := by
  have a := congrArg (mul g) (Nat.div_add_mod i n)
  rw [mul_add,←timesMul,(p.2 _).mpr (Nat.dvd_refl _),timesZero,zero_add] at a
  exact a

theorem prepend (s : Sub S) (h : Projects S g S r) (p : Period g (2^b))
    (q : Model (ker S r) (layout T)) : Model S (layout (b::T)) := by
  letI := (layout T).group
  letI : Group (Fin (2^b)) := RegisterBridge.cyclicGroup _
  obtain ⟨f,A,I,C,F⟩ := q
  let m := fun x : Fin (2^b) × (layout T).carrier => mul g x.1.val+f x.2
  have U (i : Nat) (x : (layout T).carrier) : S (mul g i+f x) :=
    s.add (s.times h.member _) (C x).1
  have Z (i : Nat) (x : (layout T).carrier) : r (mul g i+f x)=mul g i := by
    rw [h.add _ _ (s.times h.member _) (C x).1,h.on,(C x).2,rightZero]
  refine ⟨m,?_,?_,fun x => U _ _,?_⟩
  · rintro ⟨i,x⟩ ⟨j,y⟩
    change Fin (2^b) at i j
    change mul g (i+j).val+f (x+y)=(mul g i.val+f x)+(mul g j.val+f y)
    rw [A,Fin.val_add,mulMod p,mul_add,shuffle]
  · rintro ⟨i,x⟩ ⟨j,y⟩ e
    change mul g i.val+f x=mul g j.val+f y at e
    have k := congrArg r e
    rw [Z,Z] at k
    have u : i=j := Fin.ext (p.distinct _ _ i.isLt j.isLt k)
    subst j
    exact Prod.ext rfl (I x y (cancel _ _ _ e))
  intro x v
  obtain ⟨i,u⟩ := h.image _ v
  have y := s.times h.member i
  have l : r (-(mul g i))= -(mul g i) := by
    have c := h.add _ _ y (s.neg y)
    rw [opposite,h.zero,h.on] at c
    exact oppEq c.symm
  have e : ker S r (-(mul g i)+x) := by
    exact ⟨s.add (s.neg y) v,by rw [h.add _ _ (s.neg y) v,l,u,neg_add]⟩
  obtain ⟨a,d⟩ := F _ e
  refine ⟨(⟨i%(2^b),Nat.mod_lt _ p.1⟩,a),?_⟩
  change mul g (i%2^b)+f a=x
  rw [mulMod p,d,←add_assoc,opposite,zero_add]


#print axioms prepend
end RegisterLimit.Binary
