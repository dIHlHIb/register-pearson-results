import GridConverse
import ParityFamily
import Sharp

/-! Both overheads recur for arbitrarily large optimal widths. -/
namespace InfiniteSharp

theorem grid (k : Nat) :
    ∃ n, 3≤n ∧ 3*n=2^(2*k+3)+1 ∧
      Register.Feasible 3 n 1 (2^(2*k+3)) ∧
      (∀ M, Register.Feasible 3 n 1 M → 2^(2*k+3)<2*M) ∧
      ∀ a g M, a≤3 → 0<g → 0<M → ∀ d,
        DetUpper.Works 3 n 1 M (DetUpper.code a g) d → 2^(2*k+3)+2≤M := by
  obtain ⟨n,hn,eq⟩ := ParityFamily.family k
  obtain ⟨can,least⟩ := ParityFamily.optimalWidth _ _ hn eq
  refine ⟨n,hn,eq,can,least,?_⟩
  intro a g M ha hg hp d ok
  obtain ⟨loss,cap⟩ := GridConverse.necessary _ _ _ _ _ _ ha hg hp (by omega) d ok
  have active : a=3 := by
    apply Classical.byContradiction
    intro missing
    have pay := Nat.mul_le_mul_right n (show 1≤3-a by omega)
    omega
  subst a
  have step : g=1 := by omega
  rw [step,Nat.div_one] at cap
  omega

theorem shift (t : Nat) (ht : 11≤t) :
    Register.Optimal t 13 (3*t) (t+1) ∧
      ∀ a r M, a≤t → 0<M → ∀ d,
        DetUpper.Works t 13 (3*t) M (DetUpper.code a (2^r)) d → 2*(t+1)<M := by
  constructor
  · have exactCase := ExactCoarse.optimal t 13 (3*t) (by omega) (by omega) (by omega)
    rwa [show (t*13-2*(3*t)+(13-13/2)-1)/(13-13/2)=t by omega] at exactCase
  intro a r M ha hp d ok
  obtain ⟨loss,cap⟩ := GridConverse.necessary _ _ _ _ _ _ ha (Nat.two_pow_pos r) hp
    (by omega) d ok
  have tiny : r<3 := by
    apply Classical.byContradiction
    intro big
    have step : 8≤2^r := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (show 3≤r by omega)
    have pay := Nat.mul_le_mul_left a (show 7≤2^r-1 by omega)
    omega
  have cases : r=0 ∨ r=1 ∨ r=2 := by omega
  rcases cases with rfl|rfl|rfl <;> omega

theorem shiftFamily (w : Nat) (hw : 4≤w) :
    ∃ t, t+1=2^w ∧ Register.Optimal t 13 (3*t) (2^w) ∧
      ∀ a r M, a≤t → 0<M → ∀ d,
        DetUpper.Works t 13 (3*t) M (DetUpper.code a (2^r)) d → 2^(w+1)<M := by
  have big : 16≤2^w := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) hw
  let t := 2^w-1
  have eq : t+1=2^w := by unfold t; omega
  obtain ⟨opt,lower⟩ := shift t (by omega)
  rw [eq] at opt lower
  exact ⟨t,eq,opt,by rw [Nat.pow_succ,Nat.mul_comm (2^w) 2]; exact lower⟩

#print axioms grid
#print axioms shift
#print axioms shiftFamily
end InfiniteSharp
