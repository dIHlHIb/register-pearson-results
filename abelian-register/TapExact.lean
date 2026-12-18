import CutAssembly
namespace RegisterLimit.Binary
open UniqueSum UniqueSum.Group
open RegisterLower (Code msg Inputs)
open Counting (count)
open Weighted
attribute [local instance] small laneGroup dualGroup
variable {B N D t k J i j : Nat} {e : Code (Dual J)} {x : Inputs}

open Slope.Grid Readout Readout.Cut
variable {w : Nat → Mask} {dec : Dual J → Nat}

def PaidTaps (w : Nat → Mask) (t : Nat) :=
  (∀ i, i<t → ∀ j, 2≤j → j<8 → w i j=true) ∧ ∃ i, i<t ∧ w i 1=true

theorem rowOccurs (e : Code (Dual J)) (f : Row) :
    f∈asList e t ↔ ∃ i, i<t ∧ f=asRow (e i) := by
  induction t with
  | zero => simp [asList]
  | succ t ih =>
    rw [asList,List.mem_cons,ih]
    constructor
    · rintro (h|⟨i,l,u⟩)
      · exact ⟨_,by omega,h⟩
      exact ⟨_,by omega,u⟩
    rintro ⟨i,l,rfl⟩
    by_cases k : i=t
    · exact .inl (by rw [k])
    exact .inr ⟨i,by omega,rfl⟩

theorem tapped (p : ∀ i, LocalBits (w i) (e i)) (h : Required (asList e t)) :
    PaidTaps w t := by
  have u (i j n : Nat) (g : Need (asRow (e i)) n) (l : n≤j) (b : j<8) : w i j=true := by
    obtain ⟨x,r,h⟩ := g.1 j l b
    apply mustRead (p i) r
    intro a
    exact h (by simp [asRow,a]) (by simp [asRow,a])
  obtain ⟨g,f,r,h⟩ := h
  obtain ⟨i,l,rfl⟩ := (rowOccurs _ _).mp r
  exact ⟨fun i l j => u i j 2 (g _ ((rowOccurs _ _).mpr ⟨_,l,rfl⟩)),
    i,l,u i 1 1 h (by decide) (by decide)⟩

theorem payCount (p : ∀ i, i<t → ∀ j, 2≤j → j<8 → w i j=true) :
    6*t≤reads w t ∧ (∀ i, i<t → w i 1=true → 6*t+1≤reads w t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    obtain ⟨h,g⟩ := ih (fun _ l => p _ (by omega))
    have v : reads w (t+1) = reads w t+costBits (w t) := by unfold reads;rw [count]
    have b := p t (by omega)
    have k : 6+(w t 1).toNat≤costBits (w t) := by
      simp only [costBits,count,b 2 (by decide) (by decide),b 3 (by decide) (by decide),
        b 4 (by decide) (by decide),b 5 (by decide) (by decide),
        b 6 (by decide) (by decide),b 7 (by decide) (by decide),Bool.toNat_true]
      omega
    refine ⟨by omega,?_⟩
    intro i l r
    by_cases c : i=t
    · subst i;rw [r,Bool.toNat_true] at k;omega
    have := g i (by omega) r;omega

theorem rawQuiet (h : ∀ i, LocalBits (w i) (e i)) :
    missing (fun f => Quiet f.m) (asList e t) ≤ lowBits w t := by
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
      simp only [Quiet,asRow,c]
    rcases g with g|g <;> rw [g] <;> simp only [Bool.toNat_true] <;> omega


/-- A low-support optimum must use all six high bits in every row
    and also bit one in at least one row. -/
theorem tapRigidity (big : 7≤k)
    (fit : Register.Works (4*2^k) 255 D e dec) (width : J=k+4)
    (cost : 2*D+2≤204*2^k) (used : Reads (4*2^k) w e dec)
    (low : reads w (4*2^k)≤6*(4*2^k)+1) : PaidTaps w (4*2^k) := by
  have y : 128≤2^k := Nat.pow_le_pow_right (by decide : 0<2) big
  have v : 2^J=16*2^k := by rw [width];exact widePower rfl 4
  obtain ⟨f,g,l⟩ := restrictBits used fit
  have r := omissionBound fit used
  have z := lowBill (t:=4*2^k) (w:=w) (by omega)
  have L : lowBits w (4*2^k)≤33 := by omega
  have H := tightTables v ⟨k,rfl⟩ y g (by omega)
  have W := realWindow (B:=204*2^k-2) v g (by omega)
  obtain ⟨r,a,i,j,m⟩ := Cut.aligned H ⟨_,W⟩ (Nat.le_trans (rawQuiet l) L)
    (fun _ _ => Nat.le_trans (lowMissing l) L)
  exact tapped l (fromGrid H y (sharpWindow W (by rw [asLen];omega)) i j m)

/-- The minimum static input support is exactly 6t+1 bits. -/
theorem minimumTaps (big : 9≤k) (cost : 2*D+2=51*2^k) :
    (∀ R, WithinTaps (k+2) (2^k) D R → 6*2^k+1≤R) ∧
    WithinTaps (k+2) (2^k) D (6*2^k+1) := by
  refine ⟨?_,(supportBand (by omega) cost).2.1⟩
  rintro R ⟨e,d,w,h,u,r⟩
  apply Nat.le_of_not_gt;intro v
  obtain ⟨i,rfl⟩ : ∃ i, k=i+2 := ⟨k-2,by omega⟩
  rw [show 2^(i+2)=4*2^i from widePower rfl 2] at h u r v cost
  obtain ⟨p,j,l,g⟩ := tapRigidity (k:=i) (by omega) h (by omega) (by omega) u (by omega)
  have := (payCount p).2 j l g;omega

#print axioms minimumTaps
end RegisterLimit.Binary
