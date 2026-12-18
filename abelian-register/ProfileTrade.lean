import ProfileWrap
namespace RegisterLimit.Binary
open UniqueSum UniqueSum.Group
open RegisterLower (Code msg Inputs)
open Counting (count)
open Weighted
attribute [local instance] small laneGroup dualGroup
variable {B N D t k J i j : Nat} {e : Code (Dual J)} {x : Inputs}

open Slope.Grid Readout Readout.Cut
open RegisterLower (Fits least)
variable {w : Nat → Mask} {dec : Dual J → Nat} {a b : Nat}

def Joint (J t D R S : Nat) :=
  ∃ (e : Code (Dual J)) (dec : Dual J → Nat) (w : Nat → Mask) (n : Nat → Nat),
    Register.Works t 255 D e dec ∧ Reads t w e dec ∧ reads w t≤R ∧
    (∀ i, i<t → Covers t e dec i (n i)) ∧ count t n≤S

theorem wrapJoint (size : 2^J=4*t) (pos : 0<t) (cost : 51*t≤2*D) :
    Joint J t D (6*t) (5*t) := by
  refine ⟨_,_,fun _ => highOnly,fun _ => 5,wrapWorks size pos cost,
    wireLocal (fun i _ => wrapLocal J i),?_,?_,?_⟩
  · have v : costBits highOnly=6 := by decide
    unfold reads
    clear size pos cost
    induction t with
    | zero => simp [count]
    | succ t ih => rw [count,v];omega
  · intro i _
    refine ⟨fun x => x/52,fun x u => (show x/52<5 by omega),?_⟩
    intro a b _ _ h
    change a/52=b/52 at h
    apply profileOf
    cases i <;> simp [wrapTable,h]
  clear size pos cost
  induction t with
  | zero => simp [count]
  | succ t ih => rw [count];omega

/-- With the local alphabet budget fixed at 5t, the corner
    (error 51t/2, support 6t) is attained, and both coordinates are sharp. -/
theorem fiveCorner {R S : Nat} (size : 2^J=4*t) (pos : 0<t) (slots : S≤5*t) (err : 2*D≤51*t) :
    Joint J t D R S ↔ 2*D=51*t ∧ 6*t≤R ∧ 5*t=S := by
  constructor
  · rintro ⟨_,_,_,_,h,u,v,g,p⟩
    have := (localSum u h g).1
    have := (payCount (fiveBits u h g (by omega) err)).1
    omega
  rintro ⟨c,l,rfl⟩
  obtain ⟨e,d,w,n,h,u,v,g,p⟩ := wrapJoint size pos (Nat.le_of_eq c.symm)
  exact ⟨e,d,w,n,h,u,by omega,g,p⟩

/-- Losing the one extra input bit costs exactly one unit of worst error,
    even if no alphabet budget is imposed. -/
theorem oneBitGap (big : 8≤k) (cost : 2*D+2=51*2^k) (E : Nat) :
    WithinTaps (k+2) (2^k) E (6*2^k) ↔ D+1≤E := by
  constructor
  · rintro ⟨e,d,w,h,u,p⟩
    apply Nat.le_of_not_gt
    intro z
    have F : Register.Works (2^k) 255 D e d := by
      intro x v
      have := h x v;omega
    have := (exactTaps big cost).1 _ ⟨e,d,w,F,u,p⟩
    omega
  intro v
  have V : 2^(k+2)=4*2^k := widePower rfl 2
  obtain ⟨e,d,w,_,h,u,p,_⟩ := wrapJoint (D:=E) V (Nat.two_pow_pos k) (by omega)
  exact ⟨e,d,w,h,u,p⟩

#print axioms fiveCorner

#print axioms oneBitGap
end RegisterLimit.Binary
