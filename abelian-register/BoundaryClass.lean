import BoundaryFamily
namespace WordSum
open UniqueSum UniqueSum.Group
open Slope (mul mul_add delta delta_eq delta_spec cancelR imageLower imageExhaust shortCover)
open RegisterLower (rightZero cancel)
variable {G : Type} [Group G]
variable {A B C : G → Prop} {a b : Row G} {l r t : List (Row G)}
  {d e : G} {i j n m k L J : Nat}
namespace Mixed
variable {X Y D U : G → Prop} {x y z : G} {p q w : List G} {u v : Nat}

variable {P : G → Prop}

theorem Triangle.shared (h : Triangle a P d x) (t : Triangle b P d y)
    (s : Sub P) (cr : Critical b.set a.set) :
    a.set=b.set := by
  have a0 : a.set x := (h.shape _).mpr (.inr (.inr (by rw [rn]; exact s.zero)))
  have shift (v) (hv : P v) : b.set (y+v) :=
    (t.shape _).mpr (.inr (.inr (by rw [add_comm y,shiftBack]; exact hv)))
  have miss : ¬P (x+y) := by
    intro u
    have p := shift _ (s.neg u)
    rw [negSwap,←add_assoc,rn,zero_add] at p
    exact h.outside ((cr.2.2.1 _ _ p a0 (neg_add _)).2.symm ▸ s.zero)
  have cross : P (x+ -y) := by
    apply Classical.byContradiction
    intro out
    let S := plus b.set a.set
    let D (z) := S z ∧ ¬b.set z
    let T (z) := P (-(x+y)+z)
    have r : card T=card P := translateCard _ _
    have sub (z) (hz : T z) : D z := by
      let u := -(x+y)+z
      have eq : x+(y+u)=z := by unfold u; rw [←add_assoc,←add_assoc,rn,zero_add]
      refine ⟨⟨_,_,shift u hz,a0,(add_comm _ _).trans eq⟩,?_⟩
      intro v
      have np : ¬P z := by rw [←eq,←add_assoc]; exact fun e => miss ((s.move hz).mp e)
      rcases (t.shape z).mp v with g|g|g
      · exact np (g.symm ▸ s.zero)
      · exact np (g.symm ▸ h.inside)
      rw [←eq,add_assoc x,show y+u+ -y=u by rw [add_comm y,shiftBack]] at g
      exact h.outside ((s.move hz).mp g)
    have nx : D x := by
      refine ⟨subRight cr.1 _ _ a0,?_⟩
      intro u
      rcases (t.shape _).mp u with e|e|e
      · exact h.outside (e.symm ▸ s.zero)
      · exact h.outside (e.symm ▸ h.inside)
      exact out e
    have nd : D (-d) := ⟨⟨_,_,t.has,h.has,h.double s⟩,
      fun e => h.nz (cr.2.2.1 _ _ e h.has (neg_add _)).2⟩
    have nt : ¬T x := by
      unfold T; rw [negSwap,add_assoc,neg_add,rightZero]
      exact fun q => t.outside (by simpa only [doubleNeg] using s.neg q)
    have nt' : ¬T (-d) := by
      intro q
      have u := s.add q h.inside
      exact miss (by simpa only [shiftFwd,doubleNeg] using s.neg u)
    have u := inc (B:=fun z => T z ∨ z=x) (fun _ g => .inl g) nt (.inr rfl)
    have v := inc (A:=fun z => T z ∨ z=x) (B:=D)
      (by rintro z (g|rfl); exact sub _ g; exact nx)
      (fun g => g.elim nt' (fun q => h.outside (q ▸ s.neg h.inside))) nd
    have diff := minusSize (subLeft b.set cr.2.1)
    have e := cr.2.2.2
    have f : card a.set≤5 := shortCover a.set [0,d,x,x+d,x+ -d] (by
      intro v hv
      rcases (h.shape v).mp hv with rfl|rfl|g
      · simp
      · simp
      have t : x+(v+ -x)=v := by rw [add_comm,shiftFwd]
      rcases h.all _ g with z|z|z <;> rw [z] at t <;> simp [←t,rightZero])
    have := h.size
    unfold D S at v
    omega
  funext z
  apply propext
  rw [h.shape,t.shape,←s.move (x:=z+ -x) cross,←add_assoc,shiftFwd]

/-- At the first possible failure with two or more long words, the sums
form a subgroup with just one exceptional family of factor sets. -/
theorem classify (g : Good p l) (many : 2≤l.length)
    (sm : card (joint p l)<price p l) (bad : ¬Lift p l) :
    Sub (joint p l) ∨
    (p=[] ∧ card (joint p l)=9 ∧ ∃ a b d x, l.Perm [a,b] ∧ a.n=3 ∧ b.n=3 ∧
      a.set=b.set ∧ Triangle a (period (joint p l)) d x) := by
  by_cases no : Sub (joint p l)
  · exact .inl no
  have e : EdgeCase p l := ⟨g,many,(obstruction g (by omega) bad).1,bad⟩
  obtain ⟨a,r,d,x,perm,h⟩ := e.protrude no
  have f := e.perm perm
  cases r with
  | nil => have := f.many; simp at this
  | cons b r =>
    rw [jointPerm p perm] at h ⊢
    obtain ⟨rfl,rfl,y,t⟩ := f.two h
    have cr := f.pair.2.2.2
    rw [jointNil,one] at cr
    have n := f.tight
    simp only [price,costCons,costNil,List.length_nil,h.len,t.len] at n
    exact .inr ⟨rfl,by omega,a,b,d,x,perm,h.len,t.len,h.shared t (perSub _) cr,h⟩

#print axioms classify

end Mixed
end WordSum
