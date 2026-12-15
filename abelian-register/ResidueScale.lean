import ResidueByte
namespace RegisterLimit.Weighted
open UniqueSum UniqueSum.Group
open RegisterLower (Code msg)
open Slope (mul delta delta_eq)
attribute [local instance] large small double
variable {e : Code Pair10} {dec : Pair10 → Nat} {D t w : Nat}

open Counting (count)
def Witness (w n : Nat) (f : Nat → Pair10) := n=0 ∨
    (n≤quota w ∧ ∃ a b, a≤255 ∧ b+need n≤a ∧
      (f a).1.val%8=(f b).1.val%8 ∧ ((f a).2=(f b).2 ∨ 5≤w))

theorem sumLower (p : Register.Works 256 255 D e dec) (q : Nat → Nat)
    (k : Level w) (test : ∀ i, i<256 → Witness w (q i) (e i)) :
    13066+count 256 q≤2*D+10*w := by
  have a (t) (u : t≤256) : count t q≤misses mainAxis sideAxis w e t := by
    induction t with
    | zero => exact Nat.le_refl _
    | succ t ih =>
      have step : q t≤extra mainAxis sideAxis w (e t) := by
        apply extraBound
        rcases test t (by omega) with l|⟨l,x,y,v,d,h,o⟩
        · exact .inl l
        exact .inr ⟨l,x,y,v,d,lowHidden _ _ h o⟩
      rw [count,misses]
      exact Nat.add_le_add (ih (by omega)) step
  have z : mul mainAxis (2^10)=0 := by
    rw [mainAxis,prodMul]
    apply Prod.ext <;> apply Fin.ext <;> rw [cycTimes] <;> rfl
  have := markedLower pairAxes (by rfl) z k p
  have := a 256 (by decide)
  omega

open Classical

def Wide (w : Nat) (f : Nat → Pair10) :=
  ∃ a b, a≤255 ∧ b+71≤a ∧ (f a).1.val%8=(f b).1.val%8 ∧ ((f a).2=(f b).2 ∨ 5≤w)

noncomputable def wideCount (w : Nat) (e : Code Pair10) :=
  count 256 (fun i => if Wide w (e i) then 1 else 0)

theorem wideBound (p : Register.Works 256 255 D e dec) (l : w=3 ∨ w=7) :
    13066+10*wideCount w e≤2*D+10*w := by
  let q (i : Nat) := if Wide w (e i) then 10 else 0
  have b (i) (_u : i<256) : Witness w (q i) (e i) := by
    unfold q
    split
    · rename_i h
      exact .inr ⟨by rcases l with rfl|rfl <;> decide,h⟩
    exact .inl rfl
  have a (t : Nat) : count t q=10*count t (fun i => if Wide w (e i) then 1 else 0) := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [count,count,ih];unfold q;split <;> omega
  unfold wideCount
  rw [←a]
  exact sumLower p q (by unfold Level;omega) b
#print axioms sumLower
#print axioms wideBound
end RegisterLimit.Weighted
