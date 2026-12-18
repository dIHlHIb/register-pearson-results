import StableProjection
import FiberExact
namespace RegisterLimit.Binary
open UniqueSum UniqueSum.Group
open RegisterLower (Code msg Inputs)
open Counting (count)
open Weighted
attribute [local instance] small laneGroup dualGroup
variable {B N D t k J i j : Nat} {e : Code (Dual J)} {x : Inputs}

open Readout (TightFit ExactFit Commonly FiveLevels Quantizes)
variable {dec : Dual J → Nat} {Q : Nat}

theorem realWindow (size : 2^J=16*Q) (fit : Register.Works t 255 D e dec)
    (cost : 2*D≤B) :
    Window (16*(Q:Int)) (asList e t) (fun z b => (dec (entry J z b):Int)-D) B := by
  intro x z b p
  obtain ⟨y,m,u,v⟩ := realize p
  have h := fit y m
  have r : entry J (z%(16*(Q:Int))) b=entry J z b := by
    unfold entry
    simp only [size,Int.natCast_mul,Int.cast_ofNat_Int,Int.emod_emod]
  dsimp only;rw [r,←v];omega

theorem tightTables (size : 2^J=16*Q) (dim : ∃ k, Q=2^k) (big : 128≤Q)
    (fit : Register.Works (4*Q) 255 D e dec) (cost : 2*D≤204*Q+5) :
    TightFit Q (asList e (4*Q)) :=
  ⟨dim,big,asLen _ _,_,realWindow size fit cost⟩

/-- Up to three extra units of integer minimax error leave at most 190
    exceptions to the five-level restriction. -/
theorem nearStructure (big : 7≤k)
    (fit : Register.Works (4*2^k) 255 D (e : Code (Dual J)) dec)
    (width : J=k+4) (cost : 2*D≤204*2^k+5) :
    Commonly (2^k) (asList e (4*2^k)) (4*2^k-190) FiveLevels :=
  Readout.fiveStable (tightTables (by rw [width];exact Readout.widePower rfl 4)
    ⟨_,rfl⟩ (Nat.pow_le_pow_right (by decide : 0<2) big) fit cost)

/-- At the exact optimum a common rational gain suffices for all but a
    bounded number of rows. Each retained row has its own origin. -/
theorem optimalStructure (big : 7≤k)
    (fit : Register.Works (4*2^k) 255 D e dec)
    (width : J=k+4) (cost : 2*D+2≤204*2^k) :
    ∃ p, 612≤p ∧ p≤624 ∧
      Commonly (2^k) (asList e (4*2^k)) (4*2^k-302) (Quantizes p) := by
  have size : 2^J=16*2^k := by rw [width];exact Readout.widePower rfl 4
  exact Readout.uniformGrid (tightTables size ⟨_,rfl⟩
    (Nat.pow_le_pow_right (by decide : 0<2) big) fit (by omega))
    ⟨_,realWindow size fit (by omega)⟩

#print axioms nearStructure

#print axioms optimalStructure
end RegisterLimit.Binary
