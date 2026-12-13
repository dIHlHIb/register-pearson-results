import SlopeDual
import SlopeSpan
import SlopeWitness
import SlopeRescue

/-! Integer certificates for the range of the lifting argument. -/
namespace Slope.Dual
open UniqueSum UniqueSum.Group
variable {N : Nat} {G : Type} [Group G]

noncomputable def useful (c : Nat) (d : G) (l : List (RowN N G)) : Nat := by
  classical
  exact total (fun a => if Straight a d ∧ c≤q a then 1 else 0) l

def steps (c h j : Nat) : Nat := if c≤j then h else 0

private theorem maxSteps (c h : Nat) (l : List (RowN N G)) :
    total (fun a => steps c h (q a)) l ≤ h*l.length := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    change steps c h (q a) + total (fun a => steps c h (q a)) l ≤ h*(l.length+1)
    rw [Nat.mul_succ]
    unfold steps at *
    split <;> omega

private theorem countSteps (c h : Nat) (d : G) (l : List (RowN N G))
    (all : ∀ a ∈ l, Straight a d) :
    total (fun a => steps c h (q a)) l = h*useful c d l := by
  classical
  induction l with
  | nil => simp [total,useful]
  | cons a l ih =>
    have ha := all a (by simp)
    have z := ih (fun b hb => all b (by simp [hb]))
    change steps c h (q a)+total (fun a => steps c h (q a)) l =
      h*((if Straight a d ∧ c≤q a then 1 else 0) + useful c d l)
    rw [Nat.mul_add,z]
    by_cases g : c≤q a <;> simp [steps,g,ha]

theorem widthsPerm {l r : List (RowN N G)} {d : G} {w : Nat}
    (p : l.Perm r) (b : Widths d l w) : Widths d r w := by
  induction p generalizing w with
  | nil => exact b
  | cons a _ ih =>
    cases b with
    | cons h cap more => exact Widths.cons h cap (ih more)
  | swap a b l =>
    cases b with
    | cons ha ca t =>
      cases t with
      | cons hb cb z =>
        rw [Nat.add_left_comm]
        exact Widths.cons hb cb (Widths.cons ha ca z)
  | trans _ _ ih h => exact h (ih b)

private theorem scaleQ (J : Nat) (good : List (RowN N G)) :
    total (fun a => J*q a) good = J*total q good := by
  induction good with
  | nil => simp [total]
  | cons a g ih => simp only [total,List.map_cons,List.sum_cons,Nat.mul_add] at *; omega

/-- At one and the same partition, obtain the desired number of eligible
    rows and an integer lift for every row. -/
theorem lift {l : List (RowN N G)} {D M c need A C P J H K U V : Nat}
    (s : Safe l) (r : total RowN.r l ≤ 2*D) (size : (Group.elems (G:=G)).length = M)
    (dense : Charge N A C P (fun j => J*j))
    (many : Charge N U V K (steps c H))
    (pos : 0<H) (two : 2≤need)
    (budget : 2*(A*(2*D)+C*M) + J*M < 2*(P*l.length+C+J))
    (room : U*(2*D)+V*M+H*need ≤ K*l.length+V+H-1) :
    ∃ d w, Widths d l w ∧ w < M ∧ need ≤ useful c d l := by
  classical
  obtain ⟨good,bad,perm,reg,pairs,dual⟩ := partition s
  have lo := dual _ _ _ _ dense
  have hi := dual _ _ _ _ many
  rw [size] at lo hi
  have ub := Nat.mul_le_mul_left A r
  have uh := Nat.mul_le_mul_left U r
  have count : H*need ≤ total (fun a => steps c H (q a)) good+H-1 := by
    have : H ≤ H*need := by simpa using Nat.mul_le_mul_left H (by omega : 1≤need)
    omega
  have use {n : Nat} (x : total (fun a => steps c H (q a)) good ≤ H*n) : need ≤ n := by
    apply Nat.le_of_not_gt
    intro low
    have y := Nat.mul_le_mul_left H (show n+1 ≤ need by omega)
    rw [Nat.mul_succ] at y
    have u : 0 < H*need := Nat.mul_pos pos (by omega)
    omega
  have gt := use (maxSteps c H good)
  have sg := safe_perm perm s
  obtain ⟨d,all⟩ := common (safe_tail sg) (by omega) reg pairs
  have tall := use (Nat.le_of_eq (countSteps c H d good all))
  rw [scaleQ] at lo
  have big : M<2*(total q good+1) := by
    apply Nat.lt_of_not_ge
    intro le
    have z := Nat.mul_le_mul_left J le
    rw [Nat.mul_left_comm J 2, Nat.mul_succ] at z
    omega
  obtain ⟨w,widths,less⟩ := denseLift sg all (by omega)
  refine ⟨d,w,?_,by omega,?_⟩
  · -- Reordering does not change the simultaneous integer widths.
    exact widthsPerm perm.symm widths
  · unfold useful
    rw [totalPerm _ perm]
    simp only [total,List.map_append,sumCat]
    unfold useful total at tall
    omega
#print axioms lift
end Slope.Dual
