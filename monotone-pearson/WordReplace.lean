import WordCrossover
namespace TripleSearch

namespace Replace
open Mode

/-- The fee is charged on the outgoing transition from a ready state.
The last position of a pair is consumed without a second fee. -/
def Transition (a b : Mode) (u v : Bool) : Prop :=
  (a=last → b=ready) ∧ (b=last → a=ready) ∧ (b=same → u=v)

def legal (q : Nat → Mode) (x : Nat → Bool) (n : Nat) :=
  ∀ i, i<n → Transition (q i) (q (i+1)) (x i) (x (i+1))

def tick (p : Mode) : Nat := if p=ready then 1 else 0

theorem exactFee (a b : Mode) (u v : Bool) :
    Transition a b u v ↔ feeStep (u == v) a b = some (tick a) := by
  cases a <;> cases b <;> cases u <;> cases v <;>
    simp [Transition,feeStep,tick]

def cost (q : Nat → Mode) : Nat → Nat
  | 0 => 0
  | n+1 => cost q n + tick (q n)

variable {q : Nat → Mode} {x : Nat → Bool} {n i j : Nat}

theorem costMono (q : Nat → Mode) (ij : i≤j) : cost q i ≤ cost q j := by
  induction ij with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [cost]; omega

theorem jumpPays (e : q i=ready) (ij : i<j) : cost q i + 1≤cost q j := by
  have a := costMono q (i:=i+1) ij
  simp [cost,tick,e] at a
  exact a

/-- A same-mode block with no new start must keep its bit. -/
theorem constantRun (h : legal q x n) {k : Nat} (ik : i≤k) (kn : k≤n)
    (start : q i=same) (none : ∀ t, i<t → t≤k → q t≠ready) :
    q k=same ∧ x k=x i := by
  induction ik with
  | refl => exact ⟨start,rfl⟩
  | @step k ik ih =>
    change i≤k at ik
    obtain ⟨a,b⟩ := ih (by omega) (fun t l r => none t l (by omega))
    have e := h k (by omega)
    have v : q (k+1)≠last := fun r => by have := e.2.1 r; simp [a] at this
    have w := none (k+1) (by omega) (by omega)
    have u : q (k+1)=same := by cases c : q (k+1) <;> simp_all
    exact ⟨u,(e.2.2 u).symm.trans b⟩

theorem freezeFromRight (h : legal q x n) (ij : i≤j) (jn : j≤n)
    (finish : q j=same) (none : ∀ t, i<t → t<j → q t≠ready) :
    x i=x j := by
  induction ij with
  | refl => rfl
  | @step k ik ih =>
    change i≤k at ik
    have a := (h k (by omega)).2.2 finish
    by_cases z : i=k
    · rw [z]; exact a
    have v : q k≠last := fun r => by
      have := (h k (by omega)).1 r
      simp [finish] at this
    have w := none k (by omega) (by omega)
    have u : q k=same := by cases c : q k <;> simp_all
    exact (ih (by omega) u (fun t l r => none t l (by omega))).trans a

def need (p : Mode) (u v : Bool) : Bool := p==last || (p==same && u != v)

theorem payLeft (h : legal q x n) (l : 0<j) (r : j<n)
    (a : need (q 0) (x 0) (x j)=true) :
    cost q 1+1≤cost q (j+1) := by
  by_cases u : ∃ t, 0<t ∧ t≤j ∧ q t=ready
  · obtain ⟨t,lt,rt,b⟩ := u
    have := costMono q (i:=1) (j:=t) lt
    have := jumpPays b (j:=j+1) (by omega)
    omega
  have no : ∀ t, 0<t → t≤j → q t≠ready := fun t s d k => u ⟨t,s,d,k⟩
  simp only [need,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at a
  rcases a with a|⟨a,b⟩
  · exact (no 1 (by omega) l ((h 0 (by omega)).1 a)).elim
  exact (b (constantRun h (by omega) (by omega) a no).2.symm).elim

theorem payRight (h : legal q x n) (r : j+1<n)
    (a : need (q n) (x n) (x j)=true) :
    cost q (j+1)+1≤cost q n := by
  by_cases u : ∃ t, j<t ∧ t<n ∧ q t=ready
  · obtain ⟨t,lt,rt,b⟩ := u
    have := costMono q (i:=j+1) (j:=t) lt
    have := jumpPays b rt
    omega
  have no : ∀ t, j<t → t<n → q t≠ready := fun t s d k => u ⟨t,s,d,k⟩
  simp only [need,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at a
  rcases a with a|⟨a,b⟩
  · have e := h (n-1) (by omega)
    rw [Nat.sub_add_cancel (show 1≤n by omega)] at e
    exact (no (n-1) (by omega) (by omega) (e.2.1 a)).elim
  exact (b (freezeFromRight h (by omega) (by omega) a no).symm).elim

#print axioms exactFee
#print axioms payLeft
#print axioms payRight
end Replace
end TripleSearch
