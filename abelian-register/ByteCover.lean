import ByteWitness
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

/-- A local summary sufficient for the final answer in every context. -/
def Covers (t : Nat) (e : Code (Dual J)) (dec : Dual J → Nat) (i n : Nat) :=
  ∃ label : Nat → Nat, (∀ x, x≤255 → label x<n) ∧
    ∀ x y, x≤255 → y≤255 → label x=label y → profile t e dec i x=profile t e dec i y

theorem lineCount {m n : Nat} (f : Nat → Nat) (l : ∀ i, i<m → f i<n)
    (r : ∀ i j, i<m → j<m → f i=f j → i=j) : m≤n := by
  induction m generalizing n f with
  | zero => omega
  | succ m ih =>
    have := l m (by omega)
    let v i := if f i<f m then f i else f i-1
    have w (i : Nat) (h : i<m) : f i≠f m := fun e => by have := r i m (by omega) (by omega) e;omega
    have p : m≤n-1 := by
      apply ih v
      · intro i a;have := l i (by omega);have := w i a;unfold v;split <;> omega
      intro i j a b e
      have := w i a;have := w j b
      apply r i j (by omega) (by omega)
      unfold v at e;split at e <;> split at e <;> omega
    omega

theorem totalLabels {n : Nat → Nat} (p : ∀ i, i<t → 5≤n i) :
    5*t≤count t n ∧ (∀ i, i<t → 8≤n i → 5*t+3≤count t n) := by
  induction t with
  | zero => simp [count]
  | succ t ih =>
    obtain ⟨l,u⟩ := ih (fun i h => p i (by omega))
    have := p t (by omega)
    rw [count]
    refine ⟨by omega,?_⟩
    intro i h v
    by_cases a : i=t
    · subst i;omega
    have := u i (by omega) v;omega

theorem leastLabels {n : Nat → Nat} (big : 8≤k) (cost : 2*D+2=51*2^k)
    (fit : Register.Works (2^k) 255 D e dec) (width : J=k+2)
    (u : Reads (2^k) w e dec) (low : reads w (2^k)≤6*2^k+1)
    (cover : ∀ i, i<2^k → Covers (2^k) e dec i (n i)) : 5*2^k+3≤count (2^k) n := by
  obtain ⟨l,i,h,_,b⟩ := distinctProfiles big cost fit width u low
  apply (totalLabels (n:=n) (t:=2^k) ?_).2 i h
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

#print axioms leastLabels
end RegisterLimit.Binary
