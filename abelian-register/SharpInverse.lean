import SharpStart
namespace WordSum
open UniqueSum UniqueSum.Group
open Slope (mul mul_add delta delta_eq delta_spec cancelR imageLower imageExhaust shortCover)
open RegisterLower (rightZero cancel)
variable {G : Type} [Group G]
variable {A B C : G → Prop} {a b : Row G} {l r t : List (Row G)}
  {d e : G} {i j n m k L J : Nat}

def Smaller (G : Type) [Group G] (N : Nat) := ∀ t : List (Row G),
  t.length<N → 2≤t.length → safe t → Goal t

/-- Retain a straight subfamily of at least two words. Extend it by one
word if possible. Otherwise the remaining family is handled by induction. -/
theorem extendMany {N : Nat} (ih : Smaller G N) (h : safe (r++l)) (g : Straight l)
    (k : 2≤l.length) (lim : r.length+l.length≤N) : Goal (r++l) := by
  induction r generalizing l with
  | nil => exact .inl g
  | cons a r ind =>
    have perm : (r++a::l).Perm ((a::r)++l) := List.perm_middle
    have v := safePerm perm.symm h
    have u := (safeAppend.mp v).2.1
    simp only [List.length_cons] at lim
    by_cases b : Straight (a::l)
    · exact goalPerm perm (ind v b (by simp; omega) (by simp; omega))
    have q := stepUp g u b
    have m := massFloor l
    have fr := massFloor r
    have hl := minimum (safeAppend.mp v).1
    have joint := grow v
    by_cases small : r.length≤1
    · apply goalPerm perm
      right; unfold Enough cost
      simp only [massAppend,massCons,List.length_append,List.length_cons]; omega
    rcases ih r (by omega) (by omega) (safeAppend.mp v).1 with sr|er
    · have w : safe (a::(r++l)) := h
      have z := singleGrow w
      have ra := rowSize a
      by_cases more : Straight (r++l)
      · by_cases all : Straight (a::(r++l))
        · exact .inl all
        have bound := stepUp more w all
        rw [massAppend] at bound
        right; change Enough (a::(r++l))
        unfold Enough cost
        simp only [massCons,massAppend,List.length_append,List.length_cons]; omega
      have bound := combine w.1 sr g (by omega) (by omega) more
      right; change Enough (a::(r++l))
      unfold Enough cost
      simp only [massCons,massAppend,List.length_append,List.length_cons]; omega
    apply goalPerm perm
    right
    unfold Enough cost at er ⊢
    simp only [massAppend,massCons,List.length_append,List.length_cons]
    omega

theorem stdOrGoal {N : Nat} (ih : Smaller G N) (h : safe (a::l))
    (size : 2≤(a::l).length) (len : (a::l).length=N) : Standard a ∨ Goal (a::l) := by
  have k := massFloor l
  have p := minimum h.1
  have q := singleGrow h
  have m := rowSize a
  rw [List.length_cons] at size len
  by_cases z : a.n+2<card a.set
  · right
    by_cases short : l.length<2
    · right; unfold Enough cost; rw [massCons,List.length_cons]; omega
    rcases ih l (by omega) (by omega) h.1 with s|s
    · exact extendMany (r:=[a]) ih h s (by omega) (by simp; omega)
    right
    unfold Enough cost at s ⊢
    rw [massCons,List.length_cons]; omega
  by_cases small : card a.set≤a.n+1
  · rcases minimal small with u|u
    · right; right
      have w := periodicGrow (whole l h.1) (base a) (member _) h.2 u
      change card a.set+2*mass l≤card (reach (a::l)) at w
      unfold Enough cost; rw [massCons,List.length_cons]; omega
    exact .inl ⟨by omega,fun _ => u⟩
  exact .inl ⟨by omega,fun t => (small t).elim⟩

theorem inverseOrLarge (h : safe l) (size : 2≤l.length) : Goal l := by
  generalize e : l.length=n
  induction n using Nat.strongRecOn generalizing l with
  | ind n ih =>
    have recu : Smaller G n := fun t len g s => ih _ len s g rfl
    apply Classical.byContradiction
    intro no
    apply no
    apply quietGoal _ size
    refine ⟨h,?_,?_⟩
    · intro a ha
      obtain ⟨u,v,rfl⟩ := List.append_of_mem ha
      have p : (u++a::v).Perm (a::(u++v)) := List.perm_middle
      rw [p.length_eq] at size e
      exact (stdOrGoal recu (safePerm p h) size e).resolve_right
        (fun b => no (goalPerm p.symm b))
    intro a b t p st
    have q : l.Perm (t++[a,b]) := p.trans (List.perm_append_comm (l₁:=[a,b]))
    have len := q.length_eq
    rw [List.length_append] at len
    exact no (goalPerm q.symm (extendMany recu (safePerm q h) st (by simp) (by omega)))

/-- Sharp inverse theorem for one contiguous factor per word. -/
theorem inverse (h : safe l) (size : 2≤l.length)
    (small : card (reach l)+2≤mass l+2*l.length) : Straight l := by
  rcases inverseOrLarge h size with q|q
  · exact q
  unfold Enough cost at q; omega

#print axioms extendMany
#print axioms inverseOrLarge
#print axioms inverse

end WordSum
