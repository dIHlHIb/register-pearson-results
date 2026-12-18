import FreeExact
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
variable {n : Nat → Nat}

/-- The terminal lookup still determines which entries are interchangeable. -/
theorem wideProfiles {e : Code (Dual 10)} {dec : Dual 10 → Nat}
    (fit : Register.Works 256 255 6527 e dec) (u : Reads 256 w e dec)
    (low : reads w 256≤1578) :
    (∀ i, i<256 → ∀ a b, a≤255 → b≤255 → profile (256) e dec i a=profile (256) e dec i b → a≤b+51) ∧
    ∃ i, i<256 ∧ w i 1=true ∧ ∀ a b, a<8 → b<8 →
      profile (256) e dec i (mark a)=profile (256) e dec i (mark b) → a=b := by
  obtain ⟨f,g,l,c⟩ := coarsen u fit
  have O := omissionBound fit u
  have Z := lowBill (t:=256) (w:=w) (by omega)
  have L : lowBits w 256≤74 := by omega
  have W := realWindow (Q:=64) (B:=13054) (by decide) g (by decide)
  obtain ⟨p,z,v,h⟩ := byteRowsWide ⟨asLen _ _,_,W⟩ (Nat.le_trans (stillCount l) L)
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


theorem wideLabels {e : Code (Dual 10)} {dec : Dual 10 → Nat}
    (fit : Register.Works 256 255 6527 e dec)
    (u : Reads 256 w e dec) (low : reads w 256≤1578)
    (cover : ∀ i, i<256 → Covers 256 e dec i (n i)) : 1283≤count 256 n := by
  obtain ⟨l,i,h,_,b⟩ := wideProfiles fit u low
  apply (totalLabels (n:=n) (t:=256) ?_).2 i h
  · obtain ⟨f,p,q⟩ := cover i h
    apply lineCount (fun j => f (mark j)) (fun j v => p _ (markOk v))
    exact fun a b' v w e => b a b' v w (q _ _ (markOk v) (markOk w) e)
  intro j m
  obtain ⟨f,p,q⟩ := cover j m
  apply lineCount (fun a => f (52*a)) (fun a v => p _ (by omega))
  intro a b v w e
  have z := q (52*a) (52*b) (by omega) (by omega) e
  have := l j m _ _ (by omega) (by omega) z
  have := l j m _ _ (by omega) (by omega) z.symm
  omega


theorem supportGap {e : Code (Dual 10)} {dec : Dual 10 → Nat}
    (fit : Register.Works 256 255 6527 e dec)
    (u : Reads 256 w e dec) (cover : ∀ i, i<256 → Covers 256 e dec i (n i))
    (cap : count 256 n≤1282) : 1579≤reads w 256 :=
  Nat.le_of_not_gt fun h => by have := wideLabels fit u (by omega) cover;omega

/-- The upper part of the budget range already attains the free optimum. -/
theorem upperPlateau {R S : Nat} (lo : 1794≤R) :
    Joint 10 256 6527 R S ↔ 1282≤S := by
  constructor
  · rintro ⟨e,d,w,n,h,_,_,c,v⟩
    exact Nat.le_trans (freeLower h c) v
  intro p
  obtain ⟨e,d,w,n,h,u,k,c,v⟩ :=
    gainSupported (J:=10) (t:=256) (D:=6527) (by decide) (by decide) (by decide)
  exact ⟨e,d,w,n,h,u,Nat.le_trans k lo,c,Nat.le_trans v p⟩

/-- For an entire range of support budgets both endpoints are witnessed. -/
theorem jointPlateau {R S : Nat} (lo : 1537≤R) (hi : R≤1578) :
    Joint 10 256 6527 R S ↔ 1283≤S := by
  constructor
  · rintro ⟨e,d,w,n,h,u,k,c,v⟩
    exact Nat.le_trans (wideLabels h u (by omega) c) v
  intro p
  obtain ⟨e,d,w,n,h,u,k,c,v⟩ :=
    (exactLabels (k:=8) (D:=6527) (by decide) (by decide) S).mpr p
  exact ⟨e,d,w,n,h,u,Nat.le_trans k lo,c,v⟩

theorem exactTriple :
    (∀ E R, WithinTaps 10 256 E R → 6527≤E) ∧
    (∀ S, FreeLabels 10 256 6527 S ↔ 1282≤S) ∧
    (∀ R S, 1537≤R → R≤1578 → (Joint 10 256 6527 R S ↔ 1283≤S)) :=
  ⟨(supportBand (k:=8) (D:=6527) (by decide) (by decide)).2.2,freeExact,
   fun _ _ l h => jointPlateau l h⟩

#print axioms upperPlateau
#print axioms supportGap
#print axioms jointPlateau
#print axioms exactTriple
end RegisterLimit.Binary
