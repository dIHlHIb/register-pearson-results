import PlateauExact
import PlateauReverse
import CornerUpper

namespace Slope
open UniqueSum UniqueSum.Group
variable {t N c r D M k m : Nat} {G : Type} [Group G]

private theorem payBack {bad good : List (RowN N G)} {d : G}
    (hc : 2≤c) (rect : (r+1)*(c+1)=N+1) (fit : ∀ a∈good, Full c r a d)
    (safe : Safe (bad++good)) (valid : Valid (bad++good) D) (two : 2≤good.length)
    (dense : (Group.elems (G:=G)).length ≤ 2*(c*good.length)+1)
    (budget : (Group.elems (G:=G)).length+k≤c*(bad++good).length+1) :
    r*(bad++good).length+(r+1)*k ≤ 2*D := by
  have len : total q good = c*good.length := by
    clear safe valid two dense budget
    induction good with
    | nil => simp [total]
    | cons a g ih =>
      have tail := ih (fun b hb => fit b (by simp [hb]))
      have h := (fit a (by simp)).2.1
      change q a+total q g=c*(g.length+1)
      rw [Nat.mul_succ,h,tail,Nat.add_comm]
  have straight (a : RowN N G) (ha : a∈good) := (fit a ha).2.2.2
  have sp := (straightSpan straight).1
  have qmin := Nat.mul_le_mul_left c two
  rw [Nat.mul_comm c 2] at qmin
  have inj (i j : Nat) (lt : i<j) (le : j≤2*c) : mul d i≠mul d j :=
    injSpan (safe_tail safe) sp i j lt (by omega)
  obtain ⟨w,widths,less⟩ := denseLift safe straight (by omega)
  obtain ⟨j,u,v,left,amount,upper⟩ := frontBad widths
  obtain ⟨x,y,right,loss⟩ := backFull hc rect inj fit j (by omega)
  have path := pathsJoin left right
  rw [opposite] at path
  have limit := valid _ _ path
  rw [List.length_append,Nat.mul_add] at budget ⊢
  have hj : j+k ≤ c*bad.length := by omega
  have score := Nat.mul_le_mul_left (r+1) hj
  rw [Nat.mul_add,←Nat.mul_assoc] at score
  have eq : N=(r+1)*c+r := by rw [Nat.mul_succ] at rect; omega
  have sides := congrArg (fun i => i*bad.length) eq
  dsimp only at sides
  rw [Nat.add_mul] at sides
  omega

theorem below {A C E : Nat} (hc : 2≤c) (rect : (r+1)*(c+1)=N+1)
    (p : StrictPrice N c r A C E) (budget : M+k ≤ c*t+1)
    (cond : ∀ b, b≤t → E*b+(A*r+C*c)*t+C≤A*(2*D)+C*M →
      2≤t-b ∧ M≤2*(c*(t-b))+1)
    (ok : Register.Feasible t N D M) : r*t+(r+1)*k≤2*D := by
  obtain ⟨G,g,rfl,e,dec,w⟩ := ok
  obtain ⟨l,len,s,v,b⟩ := fixedWitness w
  obtain ⟨good,bad,pm,eq,pairs,bill⟩ := strictPeel rect p s
  have perm := pm.trans List.perm_append_comm
  have count := pm.length_eq
  rw [List.length_append] at count
  have up := Nat.mul_le_mul_left A b
  rw [len] at bill
  obtain ⟨two,dense⟩ := cond bad.length (by omega) (by omega)
  rw [show t-bad.length=good.length by omega] at two dense
  have ss := safe_perm perm s
  have reg := allClean hc rect eq
  obtain ⟨d,all⟩ := Dual.common (safe_tail ss) two reg pairs
  have fit (a : RowN N G) (ha : a∈good) : Full c r a d :=
    ⟨(eq a ha).1,(eq a ha).2,reg a ha,all a ha⟩
  rw [←len,perm.length_eq] at budget ⊢
  exact payBack hc rect fit ss (valid_perm perm v) two dense budget

theorem belowUniform (hc : 2≤c) (rect : (r+1)*(c+1)=N+1)
    (size : 4*((r+1)*c*k)+2 ≤ t) (cap : M+k ≤ c*t+1)
    (ok : Register.Feasible t N D M) : r*t+(r+1)*k ≤ 2*D := by
  apply Nat.le_of_not_gt
  intro cheap
  suffices enough : ∀ b, b≤t → 1*b+(2*(c+1)*r+2*(r+1)*c)*t+2*(r+1) ≤
      2*(c+1)*(2*D)+2*(r+1)*M → 2≤t-b ∧ M≤2*(c*(t-b))+1 from
    Nat.not_le_of_gt cheap (below hc rect (tangentStrict hc rect) cap enough ok)
  intro b bt bill
  have step := Nat.mul_le_mul_left (2*(c+1)) (Nat.le_of_lt cheap)
  have states := Nat.mul_le_mul_left (2*(r+1)) cap
  rw [Nat.mul_add _ M k, Nat.mul_add _ (c*t) 1, Nat.mul_one] at states
  rw [Nat.mul_add _ (r*t) ((r+1)*k)] at step
  have alg : 2*(c+1)*((r+1)*k)=2*((r+1)*c*k)+2*(r+1)*k := by
    rw [Nat.mul_succ 2 c, Nat.add_mul]
    congr 1 <;> ac_rfl
  rw [alg,←Nat.mul_assoc (2*(c+1)) r] at step
  rw [←Nat.mul_assoc (2*(r+1)) c] at states
  rw [Nat.one_mul,Nat.add_mul _ _ t] at bill
  have h : b ≤ 2*((r+1)*c*k) := by omega
  have le : t≤2*(t-b) := by omega
  have count := Nat.mul_le_mul_left c le
  rw [Nat.mul_left_comm c 2] at count
  omega

/-- A plateau to the right and a linear law to the left of every
    full rectangle. Multipliers, state capacities and widths all vary. -/
theorem twoSided (hc : 2≤c) (rect : (r+1)*(c+1)=N+1)
    (small : 4*((r+1)*c*(c*t+1-M))+2 ≤ t)
    (large : 7*((r+1)*(M-(c*t+1)))+2 ≤ t) :
    Register.Feasible t N D M ↔ r*t+(r+1)*(c*t+1-M) ≤ 2*D := by
  let a := c*t+1-M
  let b := M-(c*t+1)
  constructor
  · intro ok
    by_cases left : M≤c*t+1
    · exact belowUniform hc rect small (by omega) ok
    · have z := plateau hc rect large (by omega : M≤c*t+1+(M-(c*t+1))) ok
      rwa [Nat.sub_eq_zero_of_le (by omega : c*t+1≤M),Nat.mul_zero,Nat.add_zero]
  · intro err
    have ha := Nat.le_mul_of_pos_left (c*t+1-M) (show 0<(r+1)*c from
      Nat.mul_pos (by omega) (by omega))
    have witness := (Corner.rectangle c (r+1) hc (by omega)).upper (t:=t)
      (k:=c*t+1-M) (D:=D) (M:=M) (by omega)
      (by change c*t+1-(c*t+1-M)≤M; omega) (by simpa [Corner.rectangle] using err)
    rwa [rect,Nat.add_sub_cancel] at witness

#print axioms payBack
#print axioms below
#print axioms belowUniform
#print axioms twoSided
end Slope
