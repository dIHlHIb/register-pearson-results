import SharpBudget
namespace WordSum
open UniqueSum UniqueSum.Group
open Slope (mul mul_add delta delta_eq delta_spec cancelR imageLower imageExhaust shortCover)
open RegisterLower (rightZero cancel)
variable {G : Type} [Group G]
variable {A B C : G → Prop} {a b : Row G} {l r t : List (Row G)}
  {d e : G} {i j n m k L J : Nat}
variable {c : Row G}

structure Quiet (l : List (Row G)) : Prop where
  ok : safe l
  std : ∀ a ∈ l, Standard a
  bad : ∀ a b t, l.Perm (a::b::t) → ¬Straight [a,b]

theorem Quiet.perm (h : Quiet l) (p : l.Perm r) : Quiet r :=
  ⟨safePerm p h.ok,fun _ g => h.std _ (p.mem_iff.mpr g),fun a b t q => h.bad a b t (p.trans q)⟩

theorem Quiet.left (h : Quiet (l++r)) : Quiet l where
  ok := (safeAppend.mp h.ok).1
  std _ g := h.std _ (List.mem_append_left _ g)
  bad a b t p := h.bad a b (t++r) (p.append_right _)

theorem Quiet.right (h : Quiet (l++r)) : Quiet r :=
  (h.perm List.perm_append_comm).left

def Plain (l : List (Row G)) := ∀ a ∈ l, Directed a.set

theorem directedCost (h : Quiet [a,b]) (s : Directed a.set) (t : Directed b.set) :
    a.n+b.n+5≤card (reach [a,b]) ∧
    (card a.set≤a.n+1 → card b.set≤b.n+1 → a.n+b.n+6≤card (reach [a,b])) := by
  have u := h.std a (by simp)
  have v := h.std b (by simp)
  have bad := h.bad a b [] (.refl _)
  have extra (p : card a.set≤a.n+1) (q : card b.set≤b.n+1) :
      a.n+b.n+6≤card (reach [a,b]) := by
    have := a.long
    have := b.long
    have step := combine (l:=[a]) (r:=[b]) h.ok (u.2 p) (v.2 q)
      (by simp; omega) (by simp; omega) bad
    simp only [massCons,massNil,List.cons_append,List.nil_append] at step
    omega
  refine ⟨?_,extra⟩
  by_cases z : a.n+b.n+2<card a.set+card b.set
  · exact pairCost h.ok s t u.1 v.1 z bad
  have := rowSize a
  have := rowSize b
  have := extra (by omega) (by omega)
  omega

theorem lastRich (h : Quiet [a,b,c]) (s : Directed a.set) (t : Directed b.set)
    (hi : c.n+2≤card c.set) : Paid [a,b,c] := by
  have u := (directedCost (h.left (l:=[a,b]) (r:=[c])) s t).1
  have v := grow (l:=[a,b]) (r:=[c]) h.ok
  rw [one] at v
  simp only [List.cons_append,List.nil_append] at v
  unfold Paid; simp only [costCons,costNil]; omega

theorem three (h : Quiet [a,b,c]) (s : Directed a.set) (t : Directed b.set)
    (w : Directed c.set) : Paid [a,b,c] := by
  by_cases m : a.n+2≤card a.set
  · have p : [a,b,c].Perm [b,c,a] := List.perm_append_comm (l₁:=[a]) (l₂:=[b,c])
    exact paidPerm p.symm (lastRich (h.perm p) t w m)
  by_cases n : b.n+2≤card b.set
  · have p := (List.Perm.swap c b []).cons a
    exact paidPerm p.symm (lastRich (h.perm p) s w n)
  have u := (directedCost (h.left (l:=[a,b]) (r:=[c])) s t).2 (by omega) (by omega)
  have v := grow (l:=[a,b]) (r:=[c]) h.ok
  rw [one] at v
  simp only [List.cons_append,List.nil_append] at v
  have := rowSize c
  unfold Paid; simp only [costCons,costNil]; omega

theorem initial (h : Quiet l) (plain : Plain l) (size : 2≤l.length) : Paid l := by
  generalize e : l.length=n
  induction n using Nat.strongRecOn generalizing l with
  | ind n ih =>
    match l with
    | [] | [_] => simp at size
    | a::b::r =>
      have hp := h.left (l:=[a,b]) (r:=r)
      have s := plain a (by simp)
      have t := plain b (by simp)
      have q := (directedCost hp s t).1
      cases r with
      | nil => unfold Paid; simp only [costCons,costNil]; omega
      | cons c r =>
        by_cases len : 2≤(c::r).length
        · have tail := ih _ (by simp only [List.length_cons] at e ⊢; omega) (h.right (l:=[a,b]) (r:=c::r))
            (fun y hy => plain y (by simp [hy])) len rfl
          have v := grow (l:=[a,b]) (r:=c::r) h.ok
          simp only [List.cons_append,List.nil_append] at v
          unfold Paid at tail ⊢; rw [costCons,costCons]; omega
        cases r with
        | nil => exact three h s t (plain c (by simp))
        | cons => simp at len

theorem partition (l : List (Row G)) : ∃ r t, l.Perm (r++t) ∧ Plain t ∧
    ∀ a ∈ r, ¬Directed a.set := by
  induction l with
  | nil => exact ⟨[],[],.refl _,by simp [Plain],by simp⟩
  | cons a l ih =>
    obtain ⟨r,t,p,s,u⟩ := ih
    by_cases d : Directed a.set
    · refine ⟨r,a::t,(p.cons _).trans List.perm_middle.symm,?_,u⟩
      intro b h
      rcases List.mem_cons.mp h with rfl|h
      · exact d
      exact s _ h
    refine ⟨a::r,t,p.cons _,s,?_⟩
    intro b h
    rcases List.mem_cons.mp h with rfl|h
    · exact d
    exact u _ h

theorem quietGoal (h : Quiet l) (size : 2≤l.length) : Goal l := by
  obtain ⟨r,t,p,s,u⟩ := partition l
  have q := h.perm p
  have rows (a) (g : a∈r) := And.intro (q.left.std a g) (u _ g)
  apply goalPerm p.symm
  by_cases pay : Paid t
  · exact addRest r pay q.ok rows
  have small : ¬2≤t.length := fun g => pay (initial q.right s g)
  have len := p.length_eq
  cases t with
  | nil => exact (pay (Nat.zero_le _)).elim
  | cons a t =>
    cases t with
    | cons => simp at small
    | nil =>
      have sa := (q.right.std a (by simp)).2 (by
        unfold Paid at pay; rw [one,costCons,costNil] at pay; omega)
      cases r with
      | nil => simp at len; omega
      | cons b r =>
        have z : (r++[b,a]).Perm ((b::r)++[a]) := List.perm_middle
        have k := q.perm z.symm
        have first := k.right
        have gr := stepUp sa first.ok (first.bad b a [] (.refl _))
        have paid : Paid [b,a] := by
          have := a.long
          simp only [massCons,massNil] at gr
          unfold Paid; simp only [costCons,costNil]; omega
        exact goalPerm z (addRest r paid k.ok (fun y hy => rows y (by simp [hy])))

#print axioms initial
#print axioms quietGoal

end WordSum
