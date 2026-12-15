import AxisPeriod
import AxisLine
namespace RegisterLimit
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero cancel)
open Slope (mul mul_add cancelR delta delta_spec delta_eq)
variable {G : Type} [Group G] {S : G → Prop} {u j k : Nat} {g x y : G}

theorem shorten (a : Centered S) (hu : 0<u)
    (no : ¬∃ x, Ball S (20*u) x ∧ MinDist S (20*u) x) (p : Ball S j x) :
    Ball S (20*u-1) x := by
  induction p with
  | zero => exact Ball.mono a (Nat.zero_le _) Ball.zero
  | @cons _ x y h _ ih =>
    have w := Ball.cons h ih
    rw [Nat.sub_add_cancel (by omega : 1≤20*u)] at w
    apply Classical.byContradiction
    intro bad
    apply no
    refine ⟨_,w,?_⟩
    intro n f
    by_cases e : 20*u≤n
    · exact e
    exact (bad (Ball.mono a (by omega) f)).elim

theorem axisCorrection {E : Nat} (a : Centered S) (hu : 0<u)
    (small : card (Ball S (20*u))≤12*(u*u)) (kill : Kills G E) :
    ∃ q b, Correct S u E q b := by
  by_cases h : ∃ x, Ball S (20*u) x ∧ MinDist S (20*u) x
  · obtain ⟨_,p,r⟩ := h
    obtain ⟨g,t⟩ := longAxis a small hu p r
    obtain ⟨l,m⟩ := findNet a t small hu
    exact m.corrected kill
  refine ⟨fun _ => 0,0,by omega,rfl,by simp,by simp,?_⟩
  intro x z k e _ _
  have m : ∃ n, Ball S n x := by
    rename_i i j
    clear i j
    induction e with
    | nil => exact ⟨_,.zero⟩
    | cons h _ ih => obtain ⟨_,p⟩ := ih; exact ⟨_,.cons h p⟩
  obtain ⟨n,v⟩ := m
  exact Ball.mono a (by omega) (shorten a hu h v)
#print axioms axisCorrection
end RegisterLimit
