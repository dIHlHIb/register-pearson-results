import SharpExtend
namespace WordSum
open UniqueSum UniqueSum.Group
open Slope (mul mul_add delta delta_eq delta_spec cancelR imageLower imageExhaust shortCover)
open RegisterLower (rightZero cancel)
variable {G : Type} [Group G]
variable {A B C : G → Prop} {a b : Row G} {l r t : List (Row G)}
  {d e : G} {i j n m k L J : Nat}

theorem closedPeriod (nz : d≠0) (h : ∀ x, A x → A (d+x)) : Periodic A := by
  refine ⟨d,nz,?_⟩
  intro x; rw [add_comm x d]
  refine ⟨h _,?_⟩
  intro hx
  apply Classical.byContradiction
  intro no
  have high := inc (B:=fun y => A (d+y)) h no hx
  rw [translateCard] at high
  omega

theorem lettersOne (c : Coords a d L) : Letters d [a] L := .cons c .nil

theorem minimal (sz : card a.set≤a.n+1) : Periodic a.set ∨ Straight [a] := by
  have pre := imageExhaust a.p (a.n+1) a.set
    (fun i j ij jn => a.distinct i j ij (by omega))
    (fun i h => pref a (by omega)) sz
  have n := a.long
  let d := a.p 1
  have nz : d≠0 := ((rowWalk a).belongs (show 0<1 by omega) (by omega)).2
  have pred (j) (p : 0<j) (u : j≤a.n) : a.set (delta (a.p j) d) := by
    by_cases b : j=1
    · rw [b,show delta (a.p 1) d=0 from (delta_eq _ _ _).mpr (zero_add _).symm]
      exact base _
    exact .inr ⟨1,_,by omega,u,(delta_spec _ _).symm⟩
  by_cases back : a.set (-d)
  · left
    apply closedPeriod (d:= -d) (fun h => nz (by
      have t := neg_add d; rwa [h,zero_add] at t))
    intro x hx
    obtain ⟨i,h,rfl⟩ := pre _ hx
    rcases Nat.eq_zero_or_pos i with rfl|g
    · rwa [a.start,rightZero]
    rw [add_comm]
    exact pred _ g (by omega)
  right
  have linear (i) (u : i≤a.n) : a.p i=mul d i := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      rcases Nat.eq_zero_or_pos i with rfl|v
      · exact a.start
      obtain ⟨j,hj,e⟩ := pre _ (pred i v u)
      have lt : j<i := by
        by_cases gt : i<j
        · exact (back (.inr ⟨i,j,gt,by omega,e.symm.trans (add_comm _ _)⟩)).elim
        by_cases eq : i=j
        · subst j
          have eq := (delta_eq _ _ _).mp e
          exact (nz (cancel _ _ _ (eq.symm.trans (rightZero _).symm))).elim
        omega
      have succ : j+1=i := by
        by_cases next : j+1=i
        · exact next
        have r := ih (j+1) (by omega) (by omega)
        rw [mulRight,←ih j lt (by omega),←(delta_eq _ _ _).mp e] at r
        exact (a.distinct _ _ (by omega) u r).elim
      rw [(delta_eq _ _ _).mp e,ih j lt (by omega)]
      exact (mulRight d j).symm.trans (congrArg (mul d) succ)
  have f : Free d a.n := by
    intro i p u
    rw [←linear i u]
    exact ((rowWalk a).belongs p u).2
  refine ⟨d,a.n,lettersOne ⟨id,rfl,rfl,fun _ _ h _ => h,linear⟩,f,?_⟩
  rw [one]
  funext x; apply propext
  constructor
  · intro h
    obtain ⟨i,h,rfl⟩ := pre _ h
    exact ⟨i,by omega,linear _ (by omega)⟩
  rintro ⟨i,h,rfl⟩
  rw [←linear i h]
  exact pref a h

theorem pairSet (a b : Row G) : reach [a,b]=plus a.set b.set := by
  change reach ([a]++[b])=_
  rw [addReach,one,one]

theorem pairApart (h : safe [a,b]) : apart a.set b.set := by
  rw [safe,one] at h
  exact h.2

theorem stepUp (s : Straight l) (h : safe (a::l)) (bad : ¬Straight (a::l)) :
    2*mass l+a.n+1≤card (reach (a::l)) := by
  obtain ⟨d,L,c,f,q⟩ := s
  have lim := minimum h.1
  rw [q,raySize f] at lim
  have ok := h.2.symm
  rw [q] at ok
  have eq : reach (a::l)=plus (ray d L) a.set := by
    change plus a.set (reach l)=_
    rw [q,plusSwap]
  rw [eq]
  apply Nat.le_of_not_lt
  intro small
  obtain ⟨w,v,g,r⟩ := extension f ok (by omega)
  exact bad ⟨d,L+w,by rw [Nat.add_comm]; exact .cons v c,g,eq.trans r⟩

#print axioms minimal
#print axioms stepUp

end WordSum
