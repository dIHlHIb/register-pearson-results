import WireBound
namespace RegisterLimit.Binary
open UniqueSum UniqueSum.Group
open RegisterLower (Code msg Inputs)
open Counting (count)
open Weighted
attribute [local instance] small laneGroup dualGroup
variable {B N D t k J i j : Nat} {e : Code (Dual J)} {x : Inputs}

open Slope.Grid
variable {w : Nat → Mask} {dec : Dual J → Nat}

noncomputable def lost (w : Nat → Mask) (t j : Nat) := count t (fun i => drops j (w i))

theorem readTotal (low : expense w t≤25) :
    (∀ i, i<t → w i 6=true ∧ w i 7=true) ∧
    2*lost w t 2+lost w t 3≤expense w t ∧ lost w t 3≤lost w t 2 ∧
    6*t≤reads w t+lost w t 2+3*lost w t 3 := by
  unfold lost expense reads at *
  induction t with
  | zero => simp [count]
  | succ t ih =>
    rw [count] at low
    obtain ⟨u,v,a,b⟩ := ih (by omega)
    obtain ⟨x,y,z,o,p⟩ := takeHigh (z:=w t) (by omega)
    refine ⟨?_,?_⟩
    · intro i l;by_cases h : i=t
      · subst i;exact ⟨x,y⟩
      exact u i (by omega)
    simp only [count];omega

/-- At optimum both top bits of every byte matter. Among all rows, at
    most twelve may omit one of bits 2..7 and at most eight one of 3..7. -/
theorem requiredTaps (size : 2^J=4*t) (cost : 2*D+2≤51*t)
    (fit : Register.Works t 255 D e dec) (used : Reads t w e dec) :
    (∀ i, i<t → w i 6=true ∧ w i 7=true) ∧
      2*lost w t 2+lost w t 3≤25 ∧ 6*t≤reads w t+32 := by
  have := omissionBound fit used
  obtain ⟨p,v,a,b⟩ := readTotal (w:=w) (t:=t) (by omega)
  have h : lost w t 3≤8 := by omega
  exact ⟨p,by omega,by omega⟩

def WithinTaps (J t D R : Nat) : Prop :=
  ∃ (e : Code (Dual J)) (dec : Dual J → Nat) (w : Nat → Mask),
    Register.Works t 255 D e dec ∧ Reads t w e dec ∧ reads w t≤R

/-- The leading coefficient six is sharp for the count of bits on
    which the output depends. The finite additive gap is at most 33. -/
theorem supportBand (big : 8≤k) (cost : 2*D+2=51*2^k) :
    (∀ R, WithinTaps (k+2) (2^k) D R → 6*2^k≤R+32) ∧
    WithinTaps (k+2) (2^k) D (6*2^k+1) ∧
    (∀ E R, WithinTaps (k+2) (2^k) E R → D≤E) := by
  have size : 2^(k+2)=4*2^k := Readout.widePower rfl 2
  have p := Nat.two_pow_pos k
  refine ⟨?_,⟨_,_,_,economyWorks size p (by omega),cheapReads _ _ _,Nat.le_of_eq (tapPrice p)⟩,?_⟩
  · rintro R ⟨e,d,w,h,u,r⟩
    have := (requiredTaps size (Nat.le_of_eq cost) h u).2.2;omega
  rintro E R ⟨e,d,w,h,_,_⟩
  obtain ⟨x,y,m,n,z,r⟩ := dualCollision big e
  have a := h x m;have := h y n;rw [z] at a;omega

#print axioms requiredTaps

#print axioms supportBand
end RegisterLimit.Binary
