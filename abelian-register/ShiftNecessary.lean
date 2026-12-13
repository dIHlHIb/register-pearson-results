import OneBit
import OneNecessary

/-! Three senders, input alphabet 0..13, absolute error 9.
A common step 7 fits in 2 bits. Rounding by a common power of two
needs at least 4 bits. Any initial segment of the senders may be active. -/
namespace ShiftNecessary
open Register Counting TwoBit

theorem ordinaryGrid : Grid 3 13 9 4 := by
  exact grid 3 13 9 3 7 (by decide) (by decide) (by decide)

theorem optimal : Optimal 3 13 9 4 := by
  refine ⟨implements (toCyclic ordinaryGrid),?_⟩
  intro M good
  obtain ⟨r,fit,spent,cap⟩ := LossFrontier.certificate 3 13 9 M good
  have localBound : ∀ x : Fin 14, 13 ≤ x.val+7*(13/(x.val+1)) := by decide
  have summed := Counting.mono 3 (fun _ => 13) (fun i => r i+7*(13/(r i+1)))
    (fun i hi => localBound ⟨r i,Nat.lt_succ_of_le (fit i hi)⟩)
  rw [Counting.const,Counting.add,Counting.scale] at summed
  omega

def ShiftGrid (k : Nat) : Prop :=
  ∃ a r : Nat, a ≤ 3 ∧ a*(2^r-1)+(3-a)*13≤18 ∧ k=a*(13/(2^r))+1

theorem realizes {k : Nat} (h : ShiftGrid k) : Grid 3 13 9 k := by
  obtain ⟨a,r,ha,budget,rfl⟩ := h
  exact grid 3 13 9 a (2^r) ha (Nat.two_pow_pos _) budget

theorem ten : ShiftGrid 10 := ⟨3,2,by decide,by decide,by decide⟩

theorem shift_lower {k : Nat} (h : ShiftGrid k) : 10≤k := by
  obtain ⟨a,r,ha,budget,rfl⟩ := h
  by_cases small : r<3
  · have cases : r=0 ∨ r=1 ∨ r=2 := by omega
    rcases cases with rfl|rfl|rfl <;> simp at budget ⊢ <;> omega
  · have large := Nat.pow_le_pow_right (show 0<2 by decide) (show 3≤r by omega)
    have ge : 7 ≤ 2^r-1 := by omega
    have obs := Nat.mul_le_mul_left a ge
    omega

theorem gap : Optimal 3 13 9 (2^2) ∧ ShiftGrid 10 ∧
    ∀ k w, ShiftGrid k → k ≤ 2^w → 4 ≤ w := by
  refine ⟨optimal,ten,?_⟩
  intro k w g fits
  have enough := shift_lower g
  by_cases ok : 4≤w
  · exact ok
  have small := Nat.pow_le_pow_right (show 0<2 by decide) (show w≤3 by omega)
  omega

#print axioms ordinaryGrid
#print axioms optimal
#print axioms shift_lower
#print axioms gap

/- The dyadic obstruction also holds for actual modular evaluation and an
arbitrary decoder, even if a proposed register permits wraparound. Each
lower-bound witness collides with the zero input but has true total >18. -/
private structure Triple where
  x : Nat
  y : Nat
  z : Nat

private def sample : Nat → Triple
  | 0 => ⟨0,12,12⟩
  | 1 => ⟨12,12,11⟩
  | 2 => ⟨3,3,13⟩
  | 3 => ⟨7,13,13⟩
  | 4 => ⟨7,11,9⟩
  | 5 => ⟨8,13,9⟩
  | 6 => ⟨13,13,13⟩
  | _ => ⟨3,13,13⟩

private def Triple.input (s : Triple) : Nat → Nat
  | 0 => s.x
  | 1 => s.y
  | _ => s.z

private abbrev Witness (a r M : Nat) (s : Triple) :=
  s.x≤13 ∧ s.y≤13 ∧ s.z≤13 ∧ 18<s.x+s.y+s.z ∧
    (DetUpper.code a (2^r) 0 s.x + DetUpper.code a (2^r) 1 s.y +
      DetUpper.code a (2^r) 2 s.z)%M=0

private def select (a r M : Nat) : Nat :=
  ((List.range 8).find? (fun j => decide (Witness a r M (sample j)))).getD 0

set_option maxRecDepth 4096 in
private theorem finiteWitnesses : ∀ a : Fin 4, ∀ r : Fin 3, ∀ m : Fin 9,
    Witness a.val r.val (m.val+1) (sample (select a.val r.val (m.val+1))) := by
  unfold Witness
  decide

private theorem refute (a r M : Nat) (dec : Nat → Nat) (s : Triple) (w : Witness a r M s)
    (ok : DetUpper.Works 3 13 9 M (DetUpper.code a (2^r)) dec) : False := by
  obtain ⟨hx,hy,hz,large,hit⟩ := w
  have fits : ∀ i, i<3 → s.input i≤13 := by
    intro i hi
    have cases : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases cases with rfl|rfl|rfl <;> assumption
  have lower := (ok s.input fits).1
  have upper := (ok (fun _ => 0) (by decide +revert)).2
  simp only [Counting.count,Nat.zero_add,Triple.input,hit] at lower
  simp [Counting.count,DetUpper.code] at upper
  omega

theorem arbitrary_decoder (a r M : Nat) (ha : a≤3) (pos : 0<M) (dec : Nat → Nat)
    (ok : DetUpper.Works 3 13 9 M (DetUpper.code a (2^r)) dec) : 10≤M := by
  by_cases enough : 10≤M
  · exact enough
  by_cases sm : r<3
  · have hj := finiteWitnesses ⟨a,by omega⟩ ⟨r,sm⟩ ⟨M-1,by omega⟩
    change Witness a r (M-1+1) (sample (select a r (M-1+1))) at hj
    rw [show M-1+1=M by omega] at hj
    exact False.elim (refute a r M dec _ hj ok)
  · have powers := Nat.pow_le_pow_right (show 0<2 by decide) (show 3≤r by omega)
    have div : 7/2^r = 0 := Nat.div_eq_of_lt (by omega)
    have h : Witness a r M ⟨7,7,7⟩ := by simp [Witness,DetUpper.code,div]
    exact False.elim (refute a r M dec _ h ok)

#print axioms arbitrary_decoder
end ShiftNecessary
