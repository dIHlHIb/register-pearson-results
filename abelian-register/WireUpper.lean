import LowWire
import ReadMask
namespace RegisterLimit.Binary
open UniqueSum UniqueSum.Group
open RegisterLower (Code msg Inputs)
open Counting (count)
open Weighted
attribute [local instance] small laneGroup dualGroup
variable {B N D t k J i j : Nat} {e : Code (Dual J)} {x : Inputs}

open Slope.Grid
open RegisterLower (accum)
variable {dec : Dual J → Nat}
theorem wireLocal {z : Nat → Mask} (p : ∀ i, i<t → LocalBits (z i) (e i)) :
    Reads t z e dec := by
  intro x y hx hy h
  apply congrArg dec
  unfold msg
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [accum,accum,p t (by omega) _ _ (hx t (by omega)) (hy t (by omega)) (h t (by omega))]
    rw [ih (fun i v => p i (by omega)) (fun i v => hx i (by omega))
      (fun i v => hy i (by omega)) (fun i v => h i (by omega))]


def wiring (i : Nat) : Mask := fun j => decide (2≤j ∨ i=0 ∧ j=1)

theorem tapPrice (u : 0<t) : reads wiring t=6*t+1 := by
  unfold reads
  induction t with
  | zero => contradiction
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n =>
      have c : costBits (wiring (n+1))=6 := rfl
      have h := ih (by omega)
      rw [count,c];omega

theorem taps (J i : Nat) : LocalBits (wiring i) (economical J i) := by
  intro x y u v p
  have q : x/4=y/4 := by
    have h2 := p 2 (by decide) (by simp [wiring])
    have h3 := p 3 (by decide) (by simp [wiring])
    have h4 := p 4 (by decide) (by simp [wiring])
    have h5 := p 5 (by decide) (by simp [wiring])
    have h6 := p 6 (by decide) (by simp [wiring])
    have h7 := p 7 (by decide) (by simp [wiring])
    simp only [bit,show 2^2=4 by decide,show 2^3=8 by decide,show 2^4=16 by decide,show 2^5=32 by decide,show 2^6=64 by decide,show 2^7=128 by decide] at h2 h3 h4 h5 h6 h7
    omega
  have C : x/52=y/52 := by omega
  cases i with
  | succ i => rw [economical,economical,C]
  | zero =>
    have f := p 1 (by decide) (by decide)
    change x/2%2=y/2%2 at f
    have h : upperFlag x=upperFlag y := by
      unfold upperFlag coarse
      rw [C];apply decide_eq_decide.mpr;omega
    rw [economical,economical,h,coarse,coarse,C]

theorem cheapReads (J t D : Nat) : Reads t wiring (economical J) (readEconomical D) :=
  wireLocal (fun i _ => taps J i)

#print axioms taps
#print axioms tapPrice

#print axioms cheapReads
end RegisterLimit.Binary
