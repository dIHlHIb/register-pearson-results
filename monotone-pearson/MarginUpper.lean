import MarginRaw
import MarginReverse

namespace MarginRaw
open CorrelationKernel PieceSigns MarginRows MarginEngine
variable {x y : Seq} {n W r s G : Nat} {p q : Int}

/-- The same input class will be used for both directions. -/
structure Instance (x y : Seq) (W n r s G : Nat) (p q : Int) : Prop where
  wide : 2≤W
  short : n≤W
  size : 0<r+s
  pos : 0<G
  threshold : 0≤p ∧ p≤q ∧ 0<q
  text : Steps x (n+W)
  template : Steps y W
  xcuts : Segments x (n+W) r
  ycuts : Segments y W s
  gap : separated x y W n G p q

def outputs (x y : Seq) (W n : Nat) (p q : Int) := runs n (accepted x y W p q)

theorem tradeoff (h : Instance x y W n r s G p q) :
    let K := outputs x y W n p q
    K≤5*(1+16*(r*s)+edge r s) ∧
      ∀ B, 0<B → 16*(r*s)*G≤B^4 → K≤5*(1+65*B+edge r s) := by
  exact bounds (fun i => dot x y W i (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.wide h.short h.pos h.threshold.1 h.threshold.2.2 h.text h.template h.gap
    (inputFinite h.text h.xcuts) (reverseInput h.template h.ycuts)

/-- Every admissible pair of actual integer waveforms obeys the exponent
    1/6 bound, without a polynomial or event-list premise. -/
theorem upper (h : Instance x y W n r s G p q) :
    (outputs x y W n p q)^6≤(2000*(r+s))^6*G := by
  obtain ⟨hard,soft⟩ := tradeoff h
  apply PartExponent.sixth h.size h.pos _ _ hard soft
  · rw [Nat.pow_two]
    exact Nat.mul_le_mul_left 16 (Nat.mul_le_mul (by omega) (by omega))
  · have := h.size
    unfold edge
    omega

#print axioms tradeoff
#print axioms upper
end MarginRaw
