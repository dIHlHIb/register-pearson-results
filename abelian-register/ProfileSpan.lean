import ByteCost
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

/-- A supporting line through the five-symbol cost, strict at every
    other integer budget. -/
theorem spanPair {n : Nat} (f : Nat → Nat) (a : ∀ i, i≤255 → f i<n) :
    ∃ i j, i≤255 ∧ j≤255 ∧ f i=f j ∧ 101+(if n=5 then 0 else 1) + j≤i+10*n := by
  let d := 101+(if n=5 then 0 else 1)-10*n
  by_cases h : 11≤n
  · exact ⟨0,0,by decide,by decide,rfl,by split <;> omega⟩
  have b : n*d≤255 ∧ 1≤d := by
    exact (show ∀ n : Fin 11, let d := 101+(if n.val=5 then 0 else 1)-10*n.val
      n.val*d≤255 ∧ 1≤d by decide) ⟨n,by omega⟩
  have l (i : Nat) (u : i<n+1) : i*d≤255 := Nat.le_trans (Nat.mul_le_mul_right d (by omega)) b.1
  apply Classical.byContradiction;intro no
  have k (i j : Nat) (u : i<n+1) (v : j<n+1) (e : f (i*d)=f (j*d)) : i≤j := by
    apply Nat.le_of_not_gt;intro g
    have := Nat.mul_le_mul_right d (show j+1≤i by omega)
    rw [Nat.add_mul,Nat.one_mul] at this
    apply no;exact ⟨_,_,l i u,l j v,e,by unfold d at *;split at * <;> omega⟩
  have := lineCount (m:=n+1) (fun i => f (i*d)) (fun i u => a _ (l i u))
    (fun i j u v e => Nat.le_antisymm (k _ _ u v e) (k _ _ v u e.symm))
  omega

def pairBound (n z : Nat → Nat) (e : Code (Dual J)) (i : Nat) :=
  ∃ x y, x≤255 ∧ y≤255 ∧ e i x=e i y ∧ 101+z i+y≤x+10*n i

theorem addSpan {n z : Nat → Nat} (p : ∀ i, i<t → pairBound n z e i) :
    ∃ x y, Fits t 255 x ∧ Fits t 255 y ∧ msg t e x=msg t e y ∧
      101*t+count t z+count t y≤count t x+10*count t n := by
  induction t with
  | zero => exact ⟨fun _ => 0,fun _ => 0,fun i _ => by simp,fun i _ => by simp,rfl,by simp [count]⟩
  | succ t ih =>
    obtain ⟨x,y,u,v,h,k⟩ := ih (fun i m => p i (by omega))
    obtain ⟨a,b,l,r,g,o⟩ := p t (by omega)
    have S (z : Inputs) (i m : Nat) (a : m≤t) :
        msg m e (replaceAt z t i)=msg m e z ∧ count m (replaceAt z t i)=count m z := by
      unfold msg
      induction m with
      | zero => exact ⟨rfl,rfl⟩
      | succ m ih =>
        obtain ⟨A,B⟩ := ih (by omega)
        rw [RegisterLower.accum,RegisterLower.accum,A,count,count,B,
          show replaceAt z t i m=z m by simp [replaceAt,show m≠t by omega]]
        exact ⟨rfl,rfl⟩
    have A (z : Inputs) (i : Nat) (f : Fits t 255 z) (d : i≤255) :
        Fits (t+1) 255 (replaceAt z t i) := by
      intro j m;unfold replaceAt;split;exact d;exact f j (by omega)
    obtain ⟨X,U⟩ := S x a t (by omega)
    obtain ⟨Y,V⟩ := S y b t (by omega)
    refine ⟨_,_,A _ _ u l,A _ _ v r,?_,?_⟩
    · unfold msg at *
      rw [RegisterLower.accum,RegisterLower.accum,X,Y,h];simp [replaceAt,g]
    rw [count,count,count,count,U,V]
    simp only [replaceAt,if_true];omega

#print axioms spanPair
end RegisterLimit.Binary
