import TinyTrace
namespace RegisterLimit.Binary
open UniqueSum UniqueSum.Group
open RegisterLower (Code msg Inputs)
open Counting (count)
open Weighted
attribute [local instance] small laneGroup dualGroup
variable {B N D t k J i j : Nat} {e : Code (Dual J)} {x : Inputs}

open Slope.Grid Readout Readout.Cut
variable {w : Nat → Mask}

theorem stillCount (h : ∀ i, LocalBits (w i) (e i)) :
    missing Still (asList e t) ≤ lowBits w t := by
  unfold lowBits
  induction t with
  | zero => simp [asList,missing,count]
  | succ n ih =>
    rw [asList,missing,count]
    split
    · omega
    rename_i v
    have g : w n 0=true ∨ w n 1=true := by
      apply Classical.byContradiction
      intro k
      have d : agree (w n) 100 103 := by
        intro j l b
        have z : 2≤j := by
          by_cases q : j=0
          · subst j;exact False.elim (k (.inl b))
          by_cases q : j=1
          · subst j;exact False.elim (k (.inr b))
          omega
        exact (show ∀ j : Fin 8, 2≤j.val → bit 100 j=bit 103 j by decide) ⟨j,l⟩ z
      have c := h n 100 103 (by decide) (by decide) d
      apply v
      simp [Cut.Still,asRow,c]
    rcases g with g|g <;> rw [g] <;> simp only [Bool.toNat_true] <;> omega



/-- Rigidity at the base size, including arbitrary nonsymmetric row encoders. -/
theorem byteRigidity {e : Code (Dual 10)} {dec : Dual 10 → Nat}
    (fit : Register.Works 256 255 D e dec)
    (cost : 2*D+2≤13056) (used : Reads 256 w e dec)
    (low : reads w 256≤1537) : PaidTaps w 256 := by
  obtain ⟨f,g,l⟩ := restrictBits used fit
  have r := omissionBound fit used
  have z := lowBill (t:=256) (w:=w) (by omega)
  have L : lowBits w 256≤33 := by omega
  have W := realWindow (Q:=64) (B:=13054) (by decide) g (by omega)
  exact tapped l (byteRows ⟨asLen _ _,_,W⟩ (Nat.le_trans (stillCount l) L))

/-- At the optimum error the exact total support is 6t+1, t=2^k ≥ 256. -/
theorem exactTaps (big : 8≤k) (cost : 2*D+2=51*2^k) :
    (∀ R, WithinTaps (k+2) (2^k) D R → 6*2^k+1≤R) ∧
    WithinTaps (k+2) (2^k) D (6*2^k+1) := by
  by_cases v : k=8
  · subst k
    refine ⟨?_,(supportBand (by omega) cost).2.1⟩
    rintro R ⟨e,d,w,h,u,r⟩
    change reads w 256≤R at r
    apply Nat.le_of_not_gt;intro c
    obtain ⟨p,j,l,g⟩ := byteRigidity h (by omega) u (by omega)
    have := (payCount p).2 j l g;omega
  exact minimumTaps (by omega) cost

#print axioms byteRigidity

#print axioms exactTaps
end RegisterLimit.Binary
