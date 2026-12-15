import SharpCritical
namespace WordSum
open UniqueSum UniqueSum.Group
open Slope (mul mul_add delta delta_eq delta_spec cancelR imageLower imageExhaust shortCover)
open RegisterLower (rightZero cancel)
variable {G : Type} [Group G]
variable {A B C : G → Prop} {a b : Row G} {l r t : List (Row G)}
  {d e : G} {i j n m k L J : Nat}

def cost (l : List (Row G)) := mass l+2*l.length
def Paid (l : List (Row G)) := cost l≤card (reach l)
def Enough (l : List (Row G)) := cost l≤card (reach l)+1
def Goal (l : List (Row G)) := Straight l ∨ Enough l
def Standard (a : Row G) :=
  card a.set≤a.n+2 ∧ (card a.set≤a.n+1 → Straight [a])

@[simp] theorem costNil : cost ([] : List (Row G))=0 := rfl
@[simp] theorem costCons : cost (a::l)=a.n+2+cost l := by
  unfold cost; rw [massCons,List.length_cons]; omega
@[simp] theorem costApp : cost (l++r)=cost l+cost r := by
  unfold cost; rw [massAppend,List.length_append]; omega
theorem costPerm (p : l.Perm r) : cost l=cost r := by
  unfold cost; rw [massPerm p,p.length_eq]
theorem paidPerm (p : l.Perm r) (h : Paid l) : Paid r := by
  unfold Paid; rw [←costPerm p,←reachPerm p]; exact h
theorem goalPerm (p : l.Perm r) (h : Goal l) : Goal r := by
  rcases h with h|h
  · exact .inl (straightPerm p h)
  right; unfold Enough; rw [←costPerm p,←reachPerm p]; exact h

theorem easy (h : Paid l) : Goal l := .inr (Nat.le.step h)
theorem forward (h : Straight [a]) : Directed a.set := by
  obtain ⟨d,L,_,f,e⟩ := h
  rw [one] at e
  exact ⟨_,_,f,e⟩

theorem periodicNext (h : safe (a::l)) (p : Periodic (reach l)) :
    card (reach l)+2*a.n≤card (reach (a::l)) := by
  change _≤card (plus a.set (reach l))
  rw [plusSwap]
  exact periodicGrow (rowWalk a) (member _) (base _) h.2.symm p

theorem charge (start : Paid l)
    (h : safe (a::l)) (std : Standard a) (no : ¬Directed a.set) :
    Paid (a::l) ∨ Enough (a::l) ∧ Periodic (reach (a::l)) := by
  have sz : card a.set=a.n+2 := by
    have z : ¬card a.set≤a.n+1 := fun p => no (forward (std.2 p))
    have := std.1; omega
  have u := singleGrow h
  unfold Paid at start ⊢
  unfold Enough
  rw [costCons]
  by_cases g : a.n+2+cost l≤card (reach (a::l))
  · exact .inl g
  have crit : Critical (reach l) a.set := by
    refine ⟨member _,base _,h.2.symm,?_⟩
    rw [plusSwap]
    change _=card (reach (a::l))+1
    omega
  rcases wordCritical crit std.1 with d|q|p
  · exact (no d).elim
  · have := isolatedSize h.1 q
    have := massFloor l
    unfold cost at *
    omega
  rw [plusSwap] at p
  exact .inr ⟨by omega,p⟩

theorem addRest (r : List (Row G)) (start : Paid l)
    (h : safe (r++l)) (rows : ∀ a ∈ r, Standard a ∧ ¬Directed a.set) :
    Goal (r++l) := by
  generalize e : r.length=n
  induction n using Nat.strongRecOn generalizing l r with
  | ind n ih =>
    cases r with
    | nil => exact easy start
    | cons a r =>
      have p : (r++a::l).Perm ((a::r)++l) := List.perm_middle
      have ok := safePerm p.symm h
      have first := (safeAppend.mp ok).2.1
      have t := rows a (by simp)
      apply goalPerm p
      rcases charge start first t.1 t.2 with q|⟨q,b⟩
      · exact ih _ (by simp at e; omega) r q ok
          (fun y hy => rows y (by simp [hy])) rfl
      cases r with
      | nil => exact .inr q
      | cons c r =>
        have u : (r++c::a::l).Perm ((c::r)++a::l) := List.perm_middle
        have z := safePerm u.symm ok
        have step := periodicNext (safeAppend.mp z).2.1 b
        have paid : Paid (c::a::l) := by
          unfold Paid; rw [costCons]
          unfold Enough at q
          have := c.long
          omega
        exact goalPerm u (ih _ (by simp at e; omega) r paid z
          (fun y hy => rows y (by simp [hy])) rfl)

#print axioms addRest

end WordSum
