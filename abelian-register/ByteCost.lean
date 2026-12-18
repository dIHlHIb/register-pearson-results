import ByteCover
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

theorem profileOf (p : e i a=e i b) : profile t e dec i a=profile t e dec i b := by
  funext x
  apply congrArg dec
  have E (j : Nat) : e j (replaceAt x.val i a j)=e j (replaceAt x.val i b j) := by
    by_cases h : j=i
    · subst j;simpa [replaceAt] using p
    simp [replaceAt,h]
  unfold msg
  exact congrArg (RegisterLower.accum t) (funext E)

def prices : Nat → Nat
  | 0 => 8
  | _+1 => 5

theorem pricesCount (p : 0<t) : count t prices=5*t+3 := by
  induction t with
  | zero => omega
  | succ n ih =>
    rw [count]
    cases n with
    | zero => decide
    | succ n => rw [prices];have := ih (by omega);omega

theorem economicalCover (t J D i : Nat) :
    Covers t (economical J) (readEconomical D) i (prices i) := by
  cases i with
  | zero =>
    refine ⟨fun x => 2*coarse x+(upperFlag x).toNat,?_,?_⟩
    · intro x _
      change 2*coarse x+(upperFlag x).toNat<8
      cases upperFlag x <;> simp [coarse] <;> omega
    intro a b _ _ g
    change 2*coarse a+(upperFlag a).toNat=2*coarse b+(upperFlag b).toNat at g
    apply profileOf
    have h : coarse a=coarse b ∧ upperFlag a=upperFlag b := by
      revert g;cases upperFlag a <;> cases upperFlag b <;> simp <;> omega
    rw [economical,economical,h.1,h.2]
  | succ i =>
    refine ⟨fun x => x/52,fun x u => (show x/52<5 by omega),?_⟩
    intro a b _ _ h
    apply profileOf
    change a/52=b/52 at h
    rw [economical,economical,h]

def WithinLabels (J t D S : Nat) :=
  ∃ (e : Code (Dual J)) (dec : Dual J → Nat) (w : Nat → Mask) (n : Nat → Nat),
    Register.Works t 255 D e dec ∧ Reads t w e dec ∧ reads w t≤6*t+1 ∧
    (∀ i, i<t → Covers t e dec i (n i)) ∧ count t n≤S

/-- After minimizing worst error and static input support in order, the exact
    minimum sum of local alphabet sizes for the final function is 5t+3. -/
theorem exactLabels (big : 8≤k) (cost : 2*D+2=51*2^k) (S : Nat) :
    WithinLabels (k+2) (2^k) D S ↔ 5*2^k+3≤S := by
  constructor
  · rintro ⟨e,d,w,n,f,u,v,h,p⟩
    exact Nat.le_trans (leastLabels big cost f rfl u v h) p
  intro z
  have V : 2^(k+2)=4*2^k := widePower rfl 2
  have p := Nat.two_pow_pos k
  exact ⟨_,_,_,prices,economyWorks V p (by omega),cheapReads _ _ _,Nat.le_of_eq (tapPrice p),
    fun i _ => economicalCover _ _ _ i,by rw [pricesCount p];exact z⟩

#print axioms exactLabels
end RegisterLimit.Binary
