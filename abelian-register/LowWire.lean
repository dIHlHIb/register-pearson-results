import FiberExact
namespace RegisterLimit.Binary
open UniqueSum UniqueSum.Group
open RegisterLower (Code msg Inputs)
open Counting (count)
open Weighted
attribute [local instance] small laneGroup dualGroup
variable {B N D t k J i j : Nat} {e : Code (Dual J)} {x : Inputs}

/-- A gain-52 optimum with one special row. -/
def coarse (x : Nat) := min (x/52) 3
def upperFlag (x : Nat) := decide (52*coarse x+50≤x)

def economical (J : Nat) : Code (Dual J)
  | 0,x => entry J (coarse x) (upperFlag x)
  | _+1,x => entry J (x/52:Nat) false

theorem economyRun (J : Nat) (v : RegisterLower.Fits t 255 x) (p : 0<t) :
    ∃ z : Nat, z<4*t ∧ msg t (economical J) x=entry J z (upperFlag (x 0)) ∧
      52*z+(if upperFlag (x 0) then 50 else 0)≤count t x ∧
      count t x+2≤52*z+(if upperFlag (x 0) then 50 else 0)+51*t := by
  induction t with
  | zero => contradiction
  | succ t ih =>
    have a := v t (by omega)
    cases t with
    | zero =>
      refine ⟨coarse (x 0),by unfold coarse;omega,?_,?_⟩
      · change entry J _ _+0=_
        rw [RegisterLower.rightZero]
      simp only [upperFlag,decide_eq_true_eq,coarse,count]
      split <;> omega
    | succ t =>
      obtain ⟨z,u,m,r,w⟩ := ih (fun i l => v i (by omega)) (by omega)
      refine ⟨x (t+1)/52+z,by omega,?_,by rw [count];omega,by rw [count];omega⟩
      change entry J (x (t+1)/52:Nat) false+msg (t+1) (economical J) x=_
      rw [m,←entryAdd,Bool.false_xor,Int.natCast_add]

def readEconomical (D : Nat) (s : Dual J) :=
  52*s.1.val+(if s.2=1 then 50 else 0)+D

theorem economyWorks (size : 2^J=4*t) (pos : 0<t) (cost : 51*t≤2*D+2) :
    Register.Works t 255 D (economical J) (readEconomical D) := by
  intro x u
  obtain ⟨z,v,q,l,r⟩ := economyRun J u pos
  have lz : z<2^J := by omega
  rw [q,readEconomical,entryNat]
  simp only [Fin.val_ofNat',Nat.mod_eq_of_lt lz]
  cases w : upperFlag (x 0) <;> rw [w] at l r <;> simp at * <;> omega

#print axioms economyWorks
end RegisterLimit.Binary
