import ByteProfile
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

theorem localNeeded (big : 8≤k) (cost : 2*D+2=51*2^k)
    (fit : Register.Works (2^k) 255 D e dec) (width : J=k+2)
    (l : ∀ i, LocalBits (w i) (e i)) (low : reads w (2^k)≤6*2^k+1) :
    Required (asList e (2^k)) := by
  have v : 2^J=4*2^k := by rw [width];exact widePower rfl 2
  have u : Reads (2^k) w e dec := wireLocal (fun _ _ => l _)
  have r := omissionBound fit u
  have z := lowBill (t:=2^k) (w:=w) (by omega)
  have L : lowBits w (2^k)≤33 := by omega
  by_cases c : k=8
  · subst k
    have W := realWindow (Q:=64) (B:=13054) (by omega) fit (by omega)
    exact byteRows ⟨asLen _ _,_,W⟩ (Nat.le_trans (stillCount l) L)
  obtain ⟨i,rfl⟩ : ∃ i, k=i+2 := ⟨k-2,by omega⟩
  rw [show 2^(i+2)=4*2^i from widePower rfl 2] at fit cost L v ⊢
  have y : 128≤2^i := Nat.pow_le_pow_right (by decide : 0<2) (show 7≤i by omega)
  have S : 2^J=16*2^i := by omega
  have H := tightTables S ⟨i,rfl⟩ y fit (by omega)
  have W := realWindow (B:=204*2^i-2) S fit (by omega)
  obtain ⟨_,_,a,b,m⟩ := Cut.aligned H ⟨_,W⟩ (Nat.le_trans (rawQuiet l) L)
    (fun _ _ => Nat.le_trans (lowMissing l) L)
  exact fromGrid H y (sharpWindow W (by rw [asLen];omega)) a b m

/-- These are distinguishable by the final function, with all other inputs
    held fixed within each test. The witnesses need not use a common context. -/
theorem distinctProfiles (big : 8≤k) (cost : 2*D+2=51*2^k)
    (fit : Register.Works (2^k) 255 D e dec) (width : J=k+2)
    (u : Reads (2^k) w e dec) (low : reads w (2^k)≤6*2^k+1) :
    (∀ i, i<2^k → ∀ a b, a≤255 → b≤255 → profile (2^k) e dec i a=profile (2^k) e dec i b → a≤b+51) ∧
    ∃ i, i<2^k ∧ w i 1=true ∧ ∀ a b, a<8 → b<8 →
      profile (2^k) e dec i (mark a)=profile (2^k) e dec i (mark b) → a=b := by
  obtain ⟨f,g,l,c⟩ := coarsen u fit
  obtain ⟨p,z,v,h⟩ := localNeeded big cost g width l low
  obtain ⟨i,y,rfl⟩ := (rowOccurs _ _).mp v
  obtain ⟨x,r,d⟩ := h.1 1 (by decide) (by decide)
  refine ⟨?_,i,y,mustRead (l i) r ?_,?_⟩
  · intro j m a b A B E
    have t := c j a b A B E
    exact (p _ ((rowOccurs _ _).mpr ⟨_,m,rfl⟩)).2.1 _ _ A B (by simp [asRow,t]) (by simp [asRow,t])
  · intro t;exact d (by simp [asRow,t]) (by simp [asRow,t])
  intro a b A B E
  have t := c i _ _ (markOk A) (markOk B) E
  exact h.2.2 rfl _ _ A B (by simp [asRow,t]) (by simp [asRow,t])

#print axioms distinctProfiles
end RegisterLimit.Binary
