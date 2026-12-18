import ProfileCompact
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

def fee (r : Nat) := if r=5 then 0 else if r=4 then 2 else if r=6 then 1 else if r=7 then 5 else 9

theorem feePair {r : Nat} (f : Nat → Nat) (a : ∀ i, i≤255 → f i<r) :
    ∃ i j, i≤255 ∧ j≤255 ∧ f i=f j ∧ 101+fee r+j≤i+10*r := by
  let d := 101+fee r-10*r
  by_cases h : 11≤r
  · exact ⟨0,0,by decide,by decide,rfl,by unfold fee;repeat' first | omega | split⟩
  have b : r*d≤255 ∧ 1≤d := by
    exact (show ∀ n : Fin 11, let d := 101+fee n.val-10*n.val
      n.val*d≤255 ∧ 1≤d by decide) ⟨r,by omega⟩
  have l (i : Nat) (u : i<r+1) : i*d≤255 := Nat.le_trans (Nat.mul_le_mul_right d (by omega)) b.1
  apply Classical.byContradiction;intro no
  have k (i j : Nat) (u : i<r+1) (v : j<r+1) (e : f (i*d)=f (j*d)) : i≤j := by
    apply Nat.le_of_not_gt;intro g
    have := Nat.mul_le_mul_right d (show j+1≤i by omega)
    rw [Nat.add_mul,Nat.one_mul] at this
    apply no;exact ⟨_,_,l i u,l j v,e,by unfold d at *;omega⟩
  have := lineCount (m:=r+1) (fun i => f (i*d)) (fun i u => a _ (l i u))
    (fun i j u v e => Nat.le_antisymm (k _ _ u v e) (k _ _ v u e.symm))
  omega

def freq (n : Nat → Nat) (t k : Nat) := count t fun i => if n i=k then 1 else 0

theorem feeCount (h : ∀ i, i<t → 4≤n i ∧ n i≤7) :
    count t n + freq n t 4=5*t+freq n t 6+2*freq n t 7 ∧
    count t (fee ∘ n)=2*freq n t 4+freq n t 6+5*freq n t 7 := by
  unfold freq
  induction t with
  | zero => simp [count]
  | succ t ih =>
    obtain ⟨a,b⟩ := ih (fun i v => h _ (by omega))
    have r := h t (by omega)
    simp only [count,Function.comp_apply]
    rcases (show n t=4 ∨ n t=5 ∨ n t=6 ∨ n t=7 by omega) with e|e|e|e <;>
      simp only [e,fee] <;> simp <;> omega

def Patterns (a b c : Nat) :=
    (a=0 ∧ b=1 ∧ c=0) ∨ (a=1 ∧ b=0 ∧ c=1) ∨
    (a=1 ∧ b=2 ∧ c=0) ∨ (a=2 ∧ b=3 ∧ c=0)

theorem freeReads (e : Code (Dual J)) (dec : Dual J → Nat) (t : Nat) :
    Reads t (fun _ _ => true) e dec := by
  apply wireLocal
  intro i _ x y l v p
  have h0 := p 0 (by decide) rfl
  have h1 := p 1 (by decide) rfl
  have h2 := p 2 (by decide) rfl
  have h3 := p 3 (by decide) rfl
  have h4 := p 4 (by decide) rfl
  have h5 := p 5 (by decide) rfl
  have h6 := p 6 (by decide) rfl
  have h7 := p 7 (by decide) rfl
  have : x=y := by
    simp only [bit,show 2^0=1 by decide,show 2^1=2 by decide,show 2^2=4 by decide,show 2^3=8 by decide,show 2^4=16 by decide,show 2^5=32 by decide,show 2^6=64 by decide,show 2^7=128 by decide] at h0 h1 h2 h3 h4 h5 h6 h7
    omega
  rw [this]

theorem fourPatterns (fit : Register.Works t 255 D e dec) (cost : 2*D+2≤51*t)
    (cover : ∀ i, i<t → Covers t e dec i (n i)) (lim : count t n≤5*t+1) :
    count t n=5*t+1 ∧ (∀ i, i<t → 4≤n i ∧ n i≤7) ∧
    Patterns (freq n t 4) (freq n t 6) (freq n t 7) := by
  obtain ⟨g,f,_,c⟩ := coarsen (freeReads e dec t) fit
  have B (i : Nat) (h : i<t) : pairBound n (fee ∘ n) g i := by
    obtain ⟨q,r,m⟩ := cover i h
    obtain ⟨x,y,l,u,v,k⟩ := feePair q r
    exact ⟨_,_,l,u,c _ _ _ l u (m _ _ l u v),k⟩
  obtain ⟨x,y,l,r,q,k⟩ := addSpan B
  have F := f x l
  have G := f y r
  rw [q] at F
  have range (i : Nat) (u : i<t) : 4≤n i ∧ n i≤7 := by
    have m := bonusSmall (z:=fee ∘ n) i u
    simp only [Function.comp_apply,fee] at m
    split at m <;> first | omega | split at m <;> first | omega | split at m <;> first | omega | split at m <;> omega
  have := feeCount range
  exact ⟨by omega,range,by unfold Patterns;omega⟩

#print axioms fourPatterns
end RegisterLimit.Binary
