import WireCharge
namespace RegisterLimit.Binary
open UniqueSum UniqueSum.Group
open RegisterLower (Code msg Inputs)
open Counting (count)
open Weighted
attribute [local instance] small laneGroup dualGroup
variable {B N D t k J i j : Nat} {e : Code (Dual J)} {x : Inputs}

open Slope.Grid
variable {j i r L d C : Nat} {z : Mask} {F : V (Dual J)} {f : Nat → Dual J}

variable {w : Nat → Mask} {dec : Dual J → Nat}
def expense (w : Nat → Mask) (t : Nat) := count t (fun i => omission (w i))

theorem totalCharge (h : ∀ i, LocalBits (w i) (e i)) (t : Nat) :
    Ticket J 4 9 (asList e t) (87*(t:Int)+expense w t) := by
  induction t with
  | zero =>
    have g := baseTicket (J:=J) (C:=87) [] (w:=4) (P:=9) (fun i => (fourPrices i).2.1)
    simpa only [expense,count,asList,List.length_nil,Int.natCast_zero,Int.mul_zero,Int.add_zero] using g
  | succ n ih =>
    have g := Ticket.add (charge (h n)) ih
    rw [show (87:Int)+omission (w n)+(87*(n:Int)+expense w n)=
      87*((n+1:Nat):Int)+expense w (n+1) by unfold expense;rw [count];omega] at g
    exact g

/-- The estimate itself need only depend on the stated input bits.
    Locality of the original code tables is not assumed. -/
theorem omissionBound (fit : Register.Works t 255 D e dec) (used : Reads t w e dec) :
    87*t+expense w t≤2*D+9*(2^J+3) := by
  obtain ⟨g,h,v⟩ := restrictBits used fit
  have ok : Window ((2^J:Nat):Int) (asList g t) (fun u b => (dec (entry J u b):Int)-D) (2*D) := by
    intro x z b p
    obtain ⟨y,m,u,q⟩ := realize p
    have B := h y m
    have r : entry J (z%((2^J:Nat):Int)) b=entry J z b := by
      unfold entry;simp only [Int.emod_emod]
    dsimp only;rw [r,←q];omega
  have := (totalCharge v t).bound ok
  omega

open Classical
noncomputable def drops (j : Nat) (z : Mask) := if ∀ i, j≤i → i<8 → z i=true then 0 else 1

theorem takeHigh (small : omission z≤25) :
    z 6=true ∧ z 7=true ∧ 2*drops 2 z+drops 3 z≤omission z ∧
      drops 3 z≤drops 2 z ∧ 6≤costBits z+drops 2 z+3*drops 3 z := by
  have l : z 7=true ∧ z 6=true := by
    unfold omission at small
    split at small
    · omega
    rename_i v;simp_all
  have l7 := l.1
  have l6 := l.2
  have A : drops 3 z=if z 5=false ∨ z 4=false ∨ z 3=false then 1 else 0 := by
    unfold drops
    split <;> split <;> first | rfl | skip
    · rename_i p q
      have := p 3 (by decide) (by decide)
      have := p 4 (by decide) (by decide)
      have := p 5 (by decide) (by decide)
      simp_all
    rename_i p q
    exact False.elim (p (by
      intro i g h
      rcases show i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 by omega with rfl|rfl|rfl|rfl|rfl <;> simp_all))
  have B : drops 2 z=if z 2=false then 1 else drops 3 z := by
    have e : (∀ i, 2≤i → i<8 → z i=true) ↔ z 2=true ∧ ∀ i, 3≤i → i<8 → z i=true :=
      ⟨fun a => ⟨a 2 (by decide) (by decide),fun i s t => a _ (by omega) t⟩,
       fun a i g h => by by_cases k : i=2;rw [k,a.1];exact a.2 _ (by omega) h⟩
    unfold drops;rw [e];cases z 2 <;> simp
  refine ⟨l6,l7,?_⟩
  rw [B,A]
  unfold omission costBits
  simp only [l7,l6,count,Bool.toNat_true]
  cases z 2 <;> cases z 3 <;> cases z 4 <;> cases z 5 <;> simp <;> omega

#print axioms omissionBound
end RegisterLimit.Binary
