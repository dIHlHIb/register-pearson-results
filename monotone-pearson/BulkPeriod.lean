import FourPhase
namespace TripleSearch

namespace Bulk

def permitted (a b c d e f g : Bool) : Bool :=
  let code := 64*a.toNat+32*b.toNat+16*c.toNat+8*d.toNat+4*e.toNat+2*f.toNat+g.toNat
  [0,1,8,17,34,42,59,63,64,68,85,93,110,119,126,127].contains code

def flat (a b c d : Bool) : Bool := a==b && b==c && c==d

def mainClass (a b c d : Bool) : Bool :=
  !(flat a b c d) && (a==c || b==d)

set_option maxHeartbeats 1600000 in
theorem blocks (a b c d e f g : Bool) :
    permitted a b c d e f g = true →
    flat b c d e = flat c d e f ∧
    (flat b c d e = true → b=c ∧ c=d ∧ d=e ∧ e=f) ∧
    (flat b c d e = false → mainClass a b c d = true ∧ a=e ∧ b=f ∧ c=g) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;> decide

abbrev Stream := Nat → Bool

def valid (x : Stream) (n : Nat) : Prop :=
  ∀ i, i≤n → permitted (x i) (x (i+1)) (x (i+2)) (x (i+3))
      (x (i+4)) (x (i+5)) (x (i+6)) = true

def event (x : Stream) (i : Nat) :=
  flat (x (i+1)) (x (i+2)) (x (i+3)) (x (i+4))

variable {x : Stream} {n : Nat}

theorem propagate (h : valid x n) (i : Nat) (hi : i≤n+1) :
    event x i = event x 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have e : event x i=event x (i+1) := (blocks _ _ _ _ _ _ _ (h i (by omega))).1
    exact e.symm.trans (ih (by omega))

theorem constantCase (h : valid x n) (start : event x 0=true) :
    ∀ i, i≤n+4 → x (i+1)=x 1 := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    apply Eq.trans _ (ih (by omega))
    let j := min i n
    have hj : j≤n := Nat.min_le_right _ _
    have e := (blocks _ _ _ _ _ _ _ (h j hj)).2.1 ((propagate h j (by omega)).trans start)
    obtain ⟨a,b,c,d⟩ := e
    have hf : i=j ∨ i=j+1 ∨ i=j+2 ∨ i=j+3 := by unfold j; omega
    rcases hf with s | s | s | s <;> rw [s]
    · exact a.symm
    · exact b.symm
    · exact c.symm
    · exact d.symm

theorem periodicCase (h : valid x n) (start : event x 0=false) :
    mainClass (x 0) (x 1) (x 2) (x 3)=true ∧
    ∀ i, i≤n+2 → x (i+4)=x i := by
  refine ⟨((blocks _ _ _ _ _ _ _ (h 0 (Nat.zero_le n))).2.2 start).1,?_⟩
  intro i hi
  let j := min i n
  have hj : j≤n := Nat.min_le_right _ _
  obtain ⟨_,a,b,c⟩ := (blocks _ _ _ _ _ _ _ (h j hj)).2.2 ((propagate h j (by omega)).trans start)
  have hf : i=j ∨ i=j+1 ∨ i=j+2 := by unfold j; omega
  rcases hf with s|s|s <;> rw [s]
  · exact a.symm
  · exact b.symm
  · exact c.symm

#print axioms blocks
#print axioms propagate
#print axioms constantCase
#print axioms periodicCase
end Bulk
end TripleSearch
