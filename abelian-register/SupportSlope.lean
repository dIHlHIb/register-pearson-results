import ShortCount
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

variable {R S : Nat}

/-- At the optimal class count every individual row needs five classes
    or more. Five-class rows together can save at most twenty bits
    relative to seven per byte, counting only positive savings. -/
theorem classRigidity (big : 8≤k) (cost : 2*D+2=51*2^k)
    {e : Code (Dual (k+2))} {d : Dual (k+2) → Nat}
    (fit : Register.Works (2^k) 255 D e d) (u : Reads (2^k) w e d)
    (cover : ∀ i, i<2^k → Covers (2^k) e d i (n i)) (cap : count (2^k) n≤5*2^k+2) :
    (∀ i, i<2^k → 5≤n i) ∧ shortfall w n (2^k)≤20 ∧
    7*2^k≤reads w (2^k)+26 := by
  have M : 2^(k+2)=4*2^k := widePower rfl 2
  have O := omissionBound fit u
  have Z := (readTotal (t:=2^k) (w:=w) (by omega)).1
  obtain ⟨g,f,l,c⟩ := coarsen u fit
  have A (i : Nat) (v : i<2^k) : Few (asRow (g i)) (n i) := by
    obtain ⟨z,u,w⟩ := cover i v
    refine ⟨z,u,?_⟩
    intro x y a b k
    have := c i x y a b (w _ _ a b k)
    simp [asRow,this]
  have P := tabulate A l Z
  by_cases h : k=8
  · subst k
    have W := realWindow (Q:=64) (B:=13054) (by decide) f (by omega)
    obtain ⟨z,j⟩ := baseScarce ⟨asLen _ _,_,W⟩ P (by omega)
    have := shortCount A l Z z cap (sharpWindow W (by rw [asLen];decide))
    exact ⟨z,j,by omega⟩
  obtain ⟨i,rfl⟩ : ∃ i, k=i+2 := ⟨k-2,by omega⟩
  rw [show 2^(i+2)=4*2^i from widePower rfl 2] at f cost P cap A Z ⊢
  have y : 128≤2^i := Nat.pow_le_pow_right (by decide : 0<2) (show 7≤i by omega)
  have S : 2^(i+2+2)=16*2^i := widePower rfl 4
  have H := tightTables S ⟨i,rfl⟩ y f (by omega)
  have W := realWindow (B:=204*2^i-2) S f (by omega)
  have X : Sharp (16*↑(2^i:Nat)) (asList g (4*2^i)) := by
    exact sharpWindow W (by rw [asLen];omega)
  obtain ⟨z,j⟩ := stillScarce H X P (by omega)
  have := shortCount A l Z z cap X
  exact ⟨z,j,by omega⟩

theorem supportSlope (big : 8≤k) (cost : 2*D+2=51*2^k)
    (joint : Joint (k+2) (2^k) D R (5*2^k+2)) : 7*2^k≤R+26 := by
  obtain ⟨e,d,w,n,fit,u,K,cover,cap⟩ := joint
  have := (classRigidity big cost fit u cover cap).2.2
  omega

theorem rowLower (big : 8≤k) (cost : 2*D+2=51*2^k)
    {e : Code (Dual (k+2))} {d : Dual (k+2) → Nat}
    (fit : Register.Works (2^k) 255 D e d)
    (cover : ∀ i, i<2^k → Covers (2^k) e d i (n i)) (cap : count (2^k) n≤5*2^k+2) :
    ∀ i, i<2^k → 5≤n i :=
  (classRigidity big cost fit (freeReads e d _) cover cap).1

theorem priceBand (big : 8≤k) (cost : 2*D+2=51*2^k) :
    (∀ R, Joint (k+2) (2^k) D R (5*2^k+2) → 7*2^k≤R+26) ∧
    Joint (k+2) (2^k) D (7*2^k+2) (5*2^k+2) :=
  ⟨fun _ => supportSlope big cost,gainSupported (widePower rfl 2)
    (Nat.pow_le_pow_right (by decide : 0<2) (show 1≤k by omega)) (by omega)⟩

theorem lowerRange (big : 8≤k) (cost : 2*D+2=51*2^k)
    (lo : 6*2^k+1≤R) (hi : R+27≤7*2^k) :
    Joint (k+2) (2^k) D R S ↔ 5*2^k+3≤S := by
  constructor
  · rintro ⟨e,d,w,n,h,u,k,c,v⟩
    apply Nat.le_of_not_gt;intro low
    have := supportSlope big cost (R:=R) ⟨e,d,w,n,h,u,k,c,by omega⟩
    omega
  intro p
  obtain ⟨e,d,w,n,h,u,k,c,v⟩ := (exactLabels big cost S).mpr p
  exact ⟨e,d,w,n,h,u,Nat.le_trans k lo,c,v⟩

theorem upperRange (big : 8≤k) (cost : 2*D+2=51*2^k) (lo : 7*2^k+2≤R) :
    Joint (k+2) (2^k) D R S ↔ 5*2^k+2≤S := by
  constructor
  · rintro ⟨e,d,w,n,h,_,_,c,v⟩
    exact Nat.le_trans (uniformLower big cost h rfl c) v
  intro p
  obtain ⟨e,d,w,n,h,u,k,c,v⟩ := (priceBand big cost).2
  exact ⟨e,d,w,n,h,u,Nat.le_trans k lo,c,Nat.le_trans v p⟩

/-- The row budgets at minimum error differ by exactly one class.
    The corresponding support thresholds differ by t plus a bounded term. -/
theorem oneClass (big : 8≤k) (cost : 2*D+2=51*2^k) :
    Joint (k+2) (2^k) D (6*2^k+1) (5*2^k+3) ∧
    (∀ e, Joint (k+2) (2^k) D (6*2^k+1+e) (5*2^k+2) → 2^k≤e+27) ∧
    Joint (k+2) (2^k) D (6*2^k+1+(2^k+1)) (5*2^k+2) := by
  refine ⟨(exactLabels big cost _).mpr (Nat.le_refl _),?_,?_⟩
  · intro e h
    have := supportSlope big cost h
    omega
  rw [show 6*2^k+1+(2^k+1)=7*2^k+2 by omega]
  exact (priceBand big cost).2

theorem example256 :
    (∀ R, Joint 10 256 6527 R 1282 → 1766≤R) ∧
    Joint 10 256 6527 1794 1282 ∧
    (∀ R S, 1537≤R → R≤1765 → (Joint 10 256 6527 R S ↔ 1283≤S)) := by
  have B := priceBand (k:=8) (D:=6527) (by decide) (by decide)
  refine ⟨?_,B.2,fun R S l h =>
    lowerRange (k:=8) (D:=6527) (by decide) (by decide) l (by omega)⟩
  intro R h
  have := B.1 R h
  omega

#print axioms oneClass
#print axioms example256
#print axioms classRigidity
#print axioms rowLower
#print axioms supportSlope
#print axioms priceBand
#print axioms lowerRange
#print axioms upperRange
end RegisterLimit.Binary
