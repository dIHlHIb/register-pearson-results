import WideOrder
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

variable {Q : Nat} {s : List Row}

theorem wideNoPile {c : Nat} (h : TightFit Q s) (sharp : Sharp (16*(Q:Int)) s)
    (p : Pile s a b c) (q : Patterns a b c) : False := by
  have big := h.big
  obtain ⟨r,w,m,v,A⟩ := orderedAxis h
  obtain ⟨d,l⟩ := unitWide m h
  have z : Sharp (16*(Q:Int)) (s.map (project Q r w)) :=
    sharp.projected v ⟨d,by rw [Int.mul_comm];exact l⟩
  have tr : ∀ f, Traces f (project Q r w f) := by
    intro f i j _ _ x y
    simp [project,projected,x,y]
  have B : Large ((s.map (project Q r w)).map onBytes) (4*Q-190) Cut.Sized := by
    rw [List.map_map]
    exact A.map _ (fun f e => e f.bit)
  exact (((p.trace tr).trace onBytesTrace).sorted q).no (Q:=Q) (by omega)
    (B.reduce (by omega) (fun _ u => u)) (sharpBytes z)

theorem uniformLower (big : 8≤k) (cost : 2*D+2=51*2^k)
    (fit : Register.Works (2^k) 255 D e dec) (width : J=k+2)
    (cover : ∀ i, i<2^k → Covers (2^k) e dec i (n i)) : 5*2^k+2≤count (2^k) n := by
  by_cases h : k=8
  · subst k
    subst J
    have : D=6527 := by omega
    subst D
    exact freeLower fit cover
  apply Nat.le_of_not_gt;intro l
  obtain ⟨_,r,p⟩ := fourPatterns fit (by omega) cover (by omega)
  obtain ⟨g,f,_,c⟩ := coarsen (freeReads e dec _) fit
  have A (i : Nat) (v : i<2^k) : Few (asRow (g i)) (n i) := by
    obtain ⟨z,u,w⟩ := cover i v
    refine ⟨z,u,?_⟩
    intro x y a b k
    have := c i x y a b (w _ _ a b k)
    simp [asRow,this]
  have P := pileRows r A
  obtain ⟨i,rfl⟩ : ∃ i, k=i+2 := ⟨k-2,by omega⟩
  have size : 2^J=4*2^(i+2) := by rw [width];exact widePower rfl 2
  rw [show 2^(i+2)=4*2^i from widePower rfl 2] at f cost size P p
  have y : 128≤2^i := Nat.pow_le_pow_right (by decide : 0<2) (show 7≤i by omega)
  have S : 2^J=16*2^i := by omega
  have H := tightTables S ⟨i,rfl⟩ y f (by omega)
  have W := realWindow (B:=204*2^i-2) S f (by omega)
  exact wideNoPile H (sharpWindow W (by rw [asLen];omega)) P p

/-- Unrestricted local class cost at the minimum worst error. -/
theorem uniformExact (big : 8≤k) (cost : 2*D+2=51*2^k) (S : Nat) :
    FreeLabels (k+2) (2^k) D S ↔ 5*2^k+2≤S := by
  constructor
  · rintro ⟨e,d,n,h,c,r⟩
    exact Nat.le_trans (uniformLower big cost h rfl c) r
  intro l
  have size : 2^(k+2)=4*2^k := widePower rfl 2
  have pos : 2≤2^k := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤k by omega)
  obtain ⟨e,d,n,h,c,r⟩ := gainJoint (D:=D) size pos (by omega)
  exact ⟨e,d,n,h,c,by omega⟩

theorem uniformConflict (big : 8≤k) (cost : 2*D+2=51*2^k) (S : Nat) :
    (FreeLabels (k+2) (2^k) D S ∧ ¬WithinLabels (k+2) (2^k) D S) ↔ S=5*2^k+2 := by
  rw [uniformExact big cost,exactLabels big cost]
  omega

#print axioms uniformLower
#print axioms uniformExact
#print axioms uniformConflict
end RegisterLimit.Binary
