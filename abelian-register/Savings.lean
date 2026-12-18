import Scarcity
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

def anchors (j : Nat) : List Nat :=
  match j with
  | 2 => [0,49,98,147,200,249]
  | 3 => [0,49,98,147,196,245]
  | 4 => [0,47,96,143,192,239]
  | _ => [0,31,64,95,128,159]

def startAt (j i : Nat) := (anchors j)[i]?.getD 0

set_option maxHeartbeats 1200000 in
theorem sixAnchors (j : Nat) (h : 2≤j) (k : j≤5) :
    (∀ i : Fin 6, edge (startAt j i) j) ∧
    (∀ i l : Fin 6, l.val<i.val →
      startAt j l+(if j=2 then 53 else 57)≤startAt j i+2^j) := by
  rcases show j=2 ∨ j=3 ∨ j=4 ∨ j=5 by omega with rfl|rfl|rfl|rfl <;> decide

theorem anchorDiscount (p : Few (asRow f) 5) (a : LocalBits z f) (off : z j=false)
    (l : 2≤j) (r : j≤5) (k : Nat) (s : k≤if j=2 then 2 else 6) :
    Discount (asRow f) k := by
  left
  apply Classical.byContradiction;intro no
  obtain ⟨g,h,b⟩ := p
  obtain ⟨X,Y⟩ := sixAnchors _ l r
  have len (i : Nat) (u : i<6) : startAt j i≤255 :=
    Nat.le_trans (Nat.le_add_right _ _) (X ⟨i,u⟩).1
  have ord (i m : Nat) (u : i<6) (v : m<6) (e : g (startAt j i)=g (startAt j m)) : i≤m := by
    apply Nat.le_of_not_gt;intro lt
    have R : edge (startAt j i) j := X ⟨i,u⟩
    have A := a _ _ (len i u) R.1
      (fun t l q => R.2 ⟨t,l⟩ (by intro e;change t=j at e;rw [e,off] at q;contradiction))
    obtain ⟨c,d⟩ := b _ _ (len i u) (len m v) e
    have H := Delta.one (asRow f) R.1 (len m v)
    have B : (asRow f).m (startAt j i+2^j)=(asRow f).m (startAt j i) ∧
        (asRow f).bit (startAt j i+2^j)=(asRow f).bit (startAt j i) := by simp [asRow,A]
    rw [B.1,B.2,c,d,Int.sub_self,Bool.xor_self] at H
    have Z : startAt j m+(if j=2 then 53 else 57)≤startAt j i+2^j := Y ⟨i,u⟩ ⟨m,v⟩ lt
    exact no ⟨_,H,by split at Z <;> split at s <;> omega⟩
  have := lineCount (m:=6) (n:=5) (fun i => g (startAt j i)) (fun i u => h _ (len i u))
    (fun i m u v e => Nat.le_antisymm (ord _ _ u v e) (ord _ _ v u e.symm))
  omega

theorem localSaving (p : Few (asRow f) 5) (a : LocalBits z f)
    (h : z 6=true) (u : z 7=true) : Discount (asRow f) (7-costBits z) := by
  have K : 2≤costBits z := by simp only [costBits,count,h,u,Bool.toNat_true];omega
  by_cases b : 7≤costBits z
  · exact .inl (p.free (by omega))
  by_cases q : ∃ j, 3≤j ∧ j≤5 ∧ z j=false
  · obtain ⟨j,x,y,o⟩ := q
    exact anchorDiscount p a o (by omega) y _ (by rw [if_neg (by omega)];omega)
  have on (j : Nat) (x : 3≤j) (y : j≤5) : z j=true :=
    by cases o : z j with
    | false => exact (q ⟨j,x,y,o⟩).elim
    | true => rfl
  have A : costBits z=5+(z 0).toNat+(z 1).toNat+(z 2).toNat := by
    simp only [costBits,count,h,u,on 3 (by decide) (by decide),on 4 (by decide) (by decide),
      on 5 (by decide) (by decide),Bool.toNat_true];omega
  cases Z : z 2 with
  | false => exact anchorDiscount p a Z (by decide) (by decide) _ (by rw [if_pos rfl];omega)
  | true =>
    rw [Z] at A
    have B : agree z 100 103 := by
      intro i l v
      have : 2≤i := by
        by_cases d : i=0
        · subst i;rw [v] at A;simp only [Bool.toNat_true] at A;omega
        by_cases d : i=1
        · subst i;rw [v] at A;simp only [Bool.toNat_true] at A;omega
        omega
      exact (show ∀ j : Fin 8, 2≤j.val → bit 100 j=bit 103 j by decide) ⟨i,l⟩ this
    exact .inr ⟨by simp [Cut.Still,asRow,a _ _ (by decide) (by decide) B],
      by simp only [Bool.toNat_true] at A;omega⟩

#print axioms localSaving
end RegisterLimit.Binary
