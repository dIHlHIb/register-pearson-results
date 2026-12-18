import ProfileTaps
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

/-- Only the two endpoints of the sum of the quotients can wrap together.
    A flag in a single row separates them. -/
def wrapTable (J : Nat) : Code (Dual J)
  | 0,x => entry J (x/52:Nat) (decide (4≤x/52))
  | _+1,x => entry J (x/52:Nat) false

def wrapLookup (D : Nat) (p : Dual J) :=
  52*(if p.1.val=0 ∧ p.2=1 then 2^J else p.1.val)+D

theorem wrapSum (J : Nat) (v : Fits t 255 x) (p : 0<t) :
    ∃ z : Nat, z≤4*t ∧ msg t (wrapTable J) x=entry J z (decide (4≤x 0/52)) ∧
      52*z≤count t x ∧ count t x≤52*z+51*t ∧
      (z=0 → x 0/52=0) ∧ (z=4*t → x 0/52=4) := by
  induction t with
  | zero => omega
  | succ t ih =>
    have a := v t (by omega)
    cases t with
    | zero =>
      refine ⟨x 0/52,by omega,?_,?_⟩
      · change entry J _ _+0=_
        rw [RegisterLower.rightZero]
      simp only [count];omega
    | succ t =>
      obtain ⟨z,u,m,r,w⟩ := ih (fun i l => v i (by omega)) (by omega)
      refine ⟨x (t+1)/52+z,by omega,?_,by rw [count];omega⟩
      change entry J (x (t+1)/52:Nat) false+msg (t+1) (wrapTable J) x=_
      rw [m,←entryAdd,Bool.false_xor,Int.natCast_add]

theorem wrapWorks (size : 2^J=4*t) (pos : 0<t) (cost : 51*t≤2*D) :
    Register.Works t 255 D (wrapTable J) (wrapLookup D) := by
  intro x u
  obtain ⟨z,v,q,l,r,m,n⟩ := wrapSum J u pos
  rw [q,wrapLookup,entryNat]
  simp only [Fin.val_ofNat']
  by_cases w : z=4*t
  · rw [n w,w,←size,Nat.mod_self]
    simp;omega
  rw [Nat.mod_eq_of_lt (show z<2^J by omega)]
  by_cases y : z=0
  · rw [m y];simp [y];omega
  simp [y];omega

def highOnly : Mask := fun j => decide (2≤j)

theorem wrapLocal (J i : Nat) : LocalBits highOnly (wrapTable J i) := by
  intro x y u v p
  have q : x/4=y/4 := by
    have h2 := p 2 (by decide) (by simp [highOnly])
    have h3 := p 3 (by decide) (by simp [highOnly])
    have h4 := p 4 (by decide) (by simp [highOnly])
    have h5 := p 5 (by decide) (by simp [highOnly])
    have h6 := p 6 (by decide) (by simp [highOnly])
    have h7 := p 7 (by decide) (by simp [highOnly])
    simp only [bit,show 2^2=4 by decide,show 2^3=8 by decide,show 2^4=16 by decide,show 2^5=32 by decide,show 2^6=64 by decide,show 2^7=128 by decide] at h2 h3 h4 h5 h6 h7
    omega
  have C : x/52=y/52 := by omega

  cases i <;> simp [wrapTable,C]

#print axioms wrapWorks
end RegisterLimit.Binary
