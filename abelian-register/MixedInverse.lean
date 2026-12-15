import MixedCharge
namespace WordSum
open UniqueSum UniqueSum.Group
open Slope (mul mul_add delta delta_eq delta_spec cancelR imageLower imageExhaust shortCover)
open RegisterLower (rightZero cancel)
variable {G : Type} [Group G]
variable {A B C : G → Prop} {a b : Row G} {l r t : List (Row G)}
  {d e : G} {i j n m k L J : Nat}
namespace Mixed
variable {X Y D U : G → Prop} {x y z : G} {p q w : List G} {u v b c : Nat}

def Induct (G : Type) [Group G] (N : Nat) :=
  ∀ (l : List (Row G)) (p : List G), l.length<N → Good p l →
    card (joint p l)+2≤price p l → Lift p l

theorem eliminate (ih : Induct G n) (g : Good p (a::l)) (e : (a::l).length=n)
    (sm : card (joint p (a::l))+2≤price p (a::l)) (bad : ¬Lift p (a::l)) :
    Thin a ∧ Critical a.set (joint p l) := by
  have u := (goodCons.mp g).1
  have v := (goodCons.mp g).2
  have m := ceiling p l
  have r := rowSize a
  rw [List.length_cons] at e
  have z : ¬Directed a.set := by
    rintro ⟨d,L,f,s⟩
    obtain ⟨ok,w⟩ := replace g f s
    have sm' : card (joint (List.replicate L d++p) l)+2≤price (List.replicate L d++p) l := by
      rw [s,raySize f] at r
      have := a.long
      rw [w,price,List.length_append,List.length_replicate]
      rw [priceCons,price] at sm
      omega
    exact bad (restore s f w sm (ih l _ (by omega) ok sm'))
  rw [priceCons] at sm
  have h : a.n+2≤card a.set := by
    apply Nat.le_of_not_gt
    intro low
    rcases minimal (a:=a) (by omega) with t|t
    · have w := periodicGrow u.walk (base a) (first _ _) v t
      rw [←cons] at w
      omega
    exact z (forward t)
  have q : price p l≤card (joint p l)+1 := by
    apply Nat.le_of_not_gt
    intro t
    have := more g (ih l p (by omega) u (by omega)) bad
    omega
  have b := spend g
  exact ⟨⟨by omega,z⟩,base _,first _ _,v,by rw [←cons]; omega⟩

/-- Inverse theorem for an arbitrary number of freely selectable letters
and any list of long words. Each free letter costs two. -/
theorem inverse (h : Good p l) (sm : card (joint p l)+2≤price p l) :
    Lift p l := by
  generalize e : l.length=n
  induction n using Nat.strongRecOn generalizing p l with
  | ind n ih =>
    have recu : Induct G n := fun _ _ u g s => ih _ u g s rfl
    cases l with
    | nil =>
      rw [zeroRow,price,costNil] at sm
      exact freeLift (lev h.1 (by omega))
    | cons a l =>
      apply Classical.byContradiction
      intro bad
      obtain ⟨m,c⟩ := eliminate recu h e sm bad
      have q : (l++[a]).Perm (a::l) := List.perm_append_comm (l₂:=[a])
      have all (b) (hb : b∈l) : Thin b := by
        obtain ⟨r,t,rfl⟩ := List.append_of_mem hb
        have w : (a::(r++b::t)).Perm (b::a::(r++t)) :=
          (List.Perm.cons a List.perm_middle).trans (List.Perm.swap b a _)
        exact (eliminate recu (h.perm w) (w.length_eq.symm.trans e)
          (by rw [←jointPerm p w,←pricePerm p w]; exact sm)
          (fun g => bad (g.perm w.symm))).1
      have v := keep (h.perm q.symm) all (start h m c)
      rw [←jointPerm p q,←pricePerm p q] at sm
      rcases v with g|g|g
      · exact bad (g.1.perm q)
      · omega
      omega

theorem selections (h : Good p l) (sm : card (joint p l)+2≤price p l)
    {b : Prop} (sel : AnyPick l x b) (v : sums p y) :
    joint p l (x+y) ∧ (b ∨ y≠0 → x+y≠0) := by
  obtain ⟨d,n,m,w,c,f,s⟩ := inverse h sm
  obtain ⟨i,hi,rfl,t⟩ := subsetLift c sel
  have bound {p : List G} {n : Nat} (h : Weights d p n) {y : G} (b : sums p y) :
      ∃ j, j≤n ∧ y=mul d j := by
    induction h generalizing y with
    | nil => exact ⟨0,by omega,b⟩
    | @cons k m p x kp e _ ih =>
      obtain ⟨_,z,⟨i,hi,rfl⟩,hz,rfl⟩ := b
      obtain ⟨j,hj,rfl⟩ := ih hz
      rw [e,mulTimes,←mul_add]
      exact ⟨_,Nat.add_le_add (by simpa using Nat.mul_le_mul_right k hi) hj,rfl⟩
  obtain ⟨j,hj,rfl⟩ := bound w v
  rw [s,←mul_add]
  have u := Nat.add_le_add hi hj
  refine ⟨⟨_,u,rfl⟩,fun p => f _ ?_ u⟩
  rcases p with b|b
  · have := t b; omega
  rcases Nat.eq_zero_or_pos j with rfl|z
  · exact (b rfl).elim
  omega

#print axioms inverse
#print axioms selections

end Mixed
end WordSum
