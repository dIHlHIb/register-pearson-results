import Tabulate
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

variable {f : Nat → Dual J} {z : Mask}

/-- With only three read bits, six labels leave some same-message pair
    separated by at least 63. -/
theorem threeReads (p : Few (asRow f) 6) (a : LocalBits z f)
    (h : z 6=true) (u : z 7=true) (lo : costBits z≤3) :
    Offer [asRow f] 0 false 63 := by
  obtain ⟨g,hg,b⟩ := p
  obtain ⟨L,H,A,B,Y⟩ : ∃ L H : Nat → Nat, (∀ i, i<7 → H i≤255 ∧ L i≤255) ∧
      (∀ i, i<7 → f (L i)=f (H i)) ∧ (∀ i j, i<7 → j<i → L j+63≤H i) := by
    by_cases c : z 5=false
    · let L (i : Nat) := (i/2)*64+(i%2)*31
      have E : ∀ i : Fin 7, edge (L i) 5 := by decide
      refine ⟨L,fun i => L i+2^5,?_,?_,?_⟩
      · intro i I
        have : L i+2^5≤255 := (E ⟨i,I⟩).1
        exact ⟨this,by omega⟩
      · intro i I
        have R : edge (L i) 5 := E ⟨i,I⟩
        exact a _ _ (Nat.le_trans (Nat.le_add_right _ _) R.1) R.1
          (fun t l q => R.2 ⟨t,l⟩ (by intro e;change t=5 at e;rw [e,c] at q;contradiction))
      intro i j I J
      dsimp [L];omega
    have y : z 5=true := by cases r : z 5 <;> simp_all
    have k : ∀ j, j<5 → z j=false := by
      simp only [costBits,count,h,u,y,Bool.toNat_true] at lo
      intro j l
      cases e : z j with
      | false => rfl
      | true =>
        rcases show j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 by omega with rfl|rfl|rfl|rfl|rfl <;>
          rw [e] at lo <;> simp only [Bool.toNat_true] at lo <;> omega
    refine ⟨fun i => 32*i,fun i => 32*i+31,by intro i g;dsimp;omega,?_,
      by intro i j g q;dsimp;omega⟩
    intro i I
    apply a _ _ (by dsimp;omega) (by dsimp;omega)
    intro j l r
    have S : 5≤j := by
      apply Nat.le_of_not_gt;intro d
      rw [k j d] at r;contradiction
    exact (show ∀ i : Fin 7, ∀ j : Fin 8, 5≤j.val →
      bit (32*i.val) j=bit (32*i.val+31) j by decide) ⟨i,I⟩ ⟨j,l⟩ S
  apply Classical.byContradiction;intro no
  have ord (i j : Nat) (x : i<7) (y : j<7) (q : g (L i)=g (L j)) : i≤j := by
    apply Nat.le_of_not_gt;intro l
    obtain ⟨c,d⟩ := b _ _ (A i x).2 (A j y).2 q
    have D := Delta.one (asRow f) (A i x).1 (A j y).2
    have U : (asRow f).m (H i)=(asRow f).m (L i) ∧
        (asRow f).bit (H i)=(asRow f).bit (L i) := by simp [asRow,B i x]
    rw [U.1,U.2,c,d,Int.sub_self,Bool.xor_self] at D
    exact no ⟨_,D,by have := Y i j x l;omega⟩
  have := lineCount (m:=7) (n:=6) (fun i => g (L i)) (fun i x => hg _ (A i x).2)
    (fun i j x y m => Nat.le_antisymm (ord _ _ x y m) (ord _ _ y x m.symm))
  omega

#print axioms threeReads
end RegisterLimit.Binary
