import WireGrid
namespace RegisterLimit.Binary
open UniqueSum UniqueSum.Group
open RegisterLower (Code msg Inputs)
open Counting (count)
open Weighted
attribute [local instance] small laneGroup dualGroup
variable {B N D t k J i j : Nat} {e : Code (Dual J)} {x : Inputs}

open Slope.Grid Readout
variable {p Q : Nat} {r a : Int} {w : Nat → Mask} {dec : Dual J → Nat} {q : Nat → Int}

def lowBits (w : Nat → Mask) (t : Nat) := count t (fun i => (w i 0).toNat+(w i 1).toNat)

theorem lowBill (h : expense w t≤25) : 6*t+lowBits w t≤reads w t+32 := by
  have u : 6*t+lowBits w t≤reads w t+lost w t 2+3*lost w t 3 := by
    unfold lowBits reads lost expense at *
    induction t with
    | zero => simp [count]
    | succ n ih =>
      rw [count] at h
      have g := ih (by omega)
      obtain ⟨x,y,z,o,p⟩ := takeHigh (z:=w n) (by omega)
      have j : 6+(w n 0).toNat+(w n 1).toNat≤costBits (w n)+drops 2 (w n)+3*drops 3 (w n) := by
        by_cases d : drops 3 (w n)=0
        · have r : ∀ j, 3≤j → j<8 → w n j=true := by
            unfold drops at d;split at d
            · assumption
            omega
          have c : w n 2=true ∨ drops 2 (w n)=1 := by
            unfold drops;split
            · rename_i g;exact Or.inl (g 2 (by decide) (by decide))
            right;rfl
          simp only [costBits,count,r 3 (by decide) (by decide),r 4 (by decide) (by decide),
            r 5 (by decide) (by decide),x,y,Bool.toNat_true]
          rcases c with c|c
          · rw [c];simp only [Bool.toNat_true];omega
          omega
        simp only [costBits,count,x,y,Bool.toNat_true];omega
      simp only [count];omega
  obtain ⟨_,r,b,_⟩ := readTotal h
  omega

def Quiet (q : Nat → Int) := q 100=q 103

theorem lowMissing (h : ∀ i, LocalBits (w i) (e i)) :
    missing (fun f => Quiet (projected Q r a f)) (asList e t) ≤ lowBits w t := by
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
      simp only [Quiet,projected,asRow,c]
    rcases g with g|g <;> rw [g] <;> simp only [Bool.toNat_true] <;> omega


#print axioms lowMissing
end RegisterLimit.Binary
