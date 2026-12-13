import Plateau

namespace Slope
open UniqueSum UniqueSum.Group
open RegisterLower (cancel rightZero)
variable {N : Nat} {G : Type} [Group G]

private local instance : Std.Associative (fun a b : G => a+b) := ⟨Group.add_assoc⟩
private local instance : Std.Commutative (fun a b : G => a+b) := ⟨Group.add_comm⟩

theorem basesPerm {l l' : List (RowN N G)} (p : l.Perm l') : bases l=bases l' := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [bases,ih]
  | swap => simp only [bases]; ac_rfl
  | trans _ _ h k => exact h.trans k

theorem opposite (d : G) (j : Nat) : mul d j + mul (-d) j = 0 := by
  induction j with
  | zero => exact zero_add 0
  | succ j ih =>
    change (d+mul d j)+(-d+mul (-d) j)=0
    rw [show (d+mul d j)+(-d+mul (-d) j)=(-d+d)+(mul d j+mul (-d) j) by ac_rfl,
      neg_add,ih,zero_add]

theorem rawAppend {a b : List (RowN N G)} {g h : G} {p q x y : Nat}
    (left : Raw a g p q) (right : Raw b h x y) :
    Raw (a++b) (g+h) (p+x) (q+y) := by
  induction left with
  | nil => simpa only [List.nil_append,zero_add,Nat.zero_add] using right
  | cons hx hy eq _ ih =>
    simpa only [List.cons_append,Group.add_assoc,Nat.add_assoc] using Raw.cons hx hy eq ih

private theorem actual {l : List (RowN N G)} {g : G} {u v : Nat} (a : Raw l g u v) :
    ∃ h, Path l h u v ∧ h+bases l = g := by
  induction a with
  | nil => exact ⟨0,Path.nil,zero_add 0⟩
  | @cons a l g d u v x y hx hy eq _ ih =>
    obtain ⟨h,p,e⟩ := ih
    have hd := delta_spec d a.base
    have st : Step a (delta d a.base) x y :=
      ⟨hx,hy,by rw [←add_assoc,hd,eq]⟩
    refine ⟨_,Path.cons st p,?_⟩
    change (delta d a.base+h)+(a.base+bases l) = d+g
    rw [show (delta d a.base+h)+(a.base+bases l) =
      (delta d a.base+a.base)+(h+bases l) by ac_rfl,hd,e]

theorem rawCost {l : List (RowN N G)} {D u v : Nat} (ok : Valid l D) (root : bases l=0)
    (a : Raw l 0 u v) : u ≤ v+2*D := by
  obtain ⟨h,p,e⟩ := actual a
  rw [root,rightZero] at e
  subst h
  exact ok u v p

theorem shortWay {d : G} {M : Nat} (all : ∀ x, ∃ j, j < M ∧ x = mul d j) :
    ∀ x : G, x≠0 → ∃ j, 1≤j ∧ 2*j≤M ∧ (x=mul d j ∨ x=mul (-d) j) := by
  obtain ⟨v,small,repeatEq⟩ := all (mul d M)
  let z := M-v
  have stop : mul d z=0 := by
    apply cancel (mul d v)
    rw [←mul_add,show v+z=M by unfold z;omega,repeatEq,rightZero]
  intro x nz
  obtain ⟨w,_,p⟩ := all x
  obtain ⟨i,e,least⟩ := RegisterLower.least (fun j => x=mul d j) w p
  have lt : i<z := by
    apply Nat.lt_of_not_ge
    intro le
    have q := least (i-z) (by
      change x=mul d (i-z)
      rw [e,show mul d i=mul d z+mul d (i-z) by rw [←mul_add,Nat.add_sub_of_le le],
        stop,zero_add])
    unfold z at *
    omega
  by_cases smallI : 2*i≤M
  · have pos : i≠0 := by intro il; rw [il] at e; exact nz e
    exact ⟨i,by omega,smallI,Or.inl e⟩
  · refine ⟨z-i,by omega,by unfold z;omega,Or.inr ?_⟩
    apply cancel (mul d (z-i))
    rw [opposite,e,←mul_add,Nat.sub_add_cancel (by omega),stop]

#print axioms rawCost
#print axioms shortWay
end Slope
