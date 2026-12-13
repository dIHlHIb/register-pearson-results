import TentLoss
import PearsonGate

/-! From a packet decomposition and a calibrated threshold to exact
    Pearson acceptance. The geometric construction of the arrays and
    the decomposition of their cross-products are separate obligations. -/
namespace OVGate
open PearsonGate
def hits (z : List (Bool × Bool)) : Nat := (z.filter fun p => p.1 && p.2).length

theorem orth (z : List (Bool × Bool)) :
    hits z = 0 ↔ ∀ p ∈ z, ¬ (p.1 = true ∧ p.2 = true) := by
  induction z with
  | nil => simp [hits]
  | cons p z ih =>
    obtain ⟨a,b⟩ := p
    cases a <;> cases b <;> simp [hits] at *

theorem separate (f : Nat → Int) (L t d : Nat) (extra : Int) (z : List (Bool × Bool))
    (tpos : 0<t) (inside : 16*t<L) (ramp : ∀ i, i≤16*t → f i=(i:Int))
    (cap : extra ≤ 4*(t:Int)) (onCenter : d=0 → extra= -4*(hits z:Int)) :
    let score := TentLoss.R f L d+extra
    let E := TentLoss.R f L 0
    (score ≤ E-4 ∨ E ≤ score) ∧
    (E ≤ score ↔ d=0 ∧ ∀ p ∈ z, ¬ (p.1 = true ∧ p.2 = true)) := by
  dsimp
  rw [← orth]
  by_cases h : d=0
  · have := onCenter h
    subst d
    omega
  · have := TentLoss.gated f L t d extra inside (by omega) ramp cap
    omega

/-- Scores here are multiplied by the window length. The calibrated
    gap is therefore 4W. Uses raw finite sums before centering. -/
theorem decision (idx : List Int) (b c : Int) (u v : Int → Int)
    (f : Nat → Int) (L t d : Nat) (extra : Int) (z : List (Bool × Bool))
    (hu : moments idx u) (hv : moments idx v) (len : 0 < idx.length)
    (tpos : 0<t) (inside : 16*t<L) (ramp : ∀ i, i≤16*t → f i=(i:Int))
    (cap : extra ≤ 4*(t:Int)) (onCenter : d=0 → extra= -4*(hits z:Int))
    (decomp : total idx (fun i => u i*v i) = TentLoss.R f L d+extra) :
    let x := fun i => 4*i+b+u i
    let y := fun i => 4*i+c+v i
    let W := (idx.length:Int)
    let V := cov idx (fun i => 4*i) (fun i => 4*i)
    let A := V+W*total idx (fun i => u i*u i)
    let B := V+W*total idx (fun i => v i*v i)
    let high := V+W*TentLoss.R f L 0
    10000*10000*((high-4*W)*(high-4*W)) ≤ 9999*9999*(A*B) →
    9999*9999*(A*B) < 10000*10000*(high*high) →
    (passes 9999 10000 (cov idx x x) (cov idx y y) (cov idx x y) ↔
      d=0 ∧ ∀ p ∈ z, ¬ (p.1 = true ∧ p.2 = true)) := by
  intro x y W V A B high low up
  let score := TentLoss.R f L d+extra
  let E := TentLoss.R f L 0
  have wp : 0<W := by unfold W; omega
  obtain ⟨cross,xx,yy⟩ := pearson idx b c u v hu hv
  have cx : cov idx x y = V+W*score := by rw [decomp] at cross; exact cross
  have ax : cov idx x x = A := xx
  have byy : cov idx y y = B := yy
  have sep := separate f L t d extra z tpos inside ramp cap onCenter
  change (score ≤ E-4 ∨ E ≤ score) ∧ (E ≤ score ↔ _) at sep
  have hq : high=V+W*E := rfl
  have limit : V+W*score ≤ high-4*W ∨ high ≤ V+W*score := by
    rcases sep.1 with h|h
    · have r := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt wp)
      rw [Int.mul_sub,Int.mul_comm W 4] at r
      omega
    · have := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt wp)
      omega
  rw [cx,ax,byy]
  have eq := gate 9999 10000 A B (high-4*W) (4*W) (V+W*score)
    (by omega) low (by rw [Int.sub_add_cancel]; exact up)
    (by rw [Int.sub_add_cancel]; exact limit)
  rw [Int.sub_add_cancel] at eq
  rw [eq,←sep.2,hq,Int.add_le_add_iff_left]
  constructor
  · intro h
    by_cases le : E ≤ score
    · exact le
    have := Int.mul_lt_mul_of_pos_left (show score<E by omega) wp
    omega
  · exact fun h => Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt wp)

#print axioms separate
#print axioms decision
end OVGate
