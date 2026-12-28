/- dIHlHIb. AI-generated mathematics and code. No human review.
   VARIATION, the normalized jump bound. -/
import Std
namespace PearsonEdge
-- a/√V, b/√W are the two scores, V ≥ W. Test the exact squared
-- separation against every rational upper enclosure of its LHS.
-- The cross term is -2ab√(VW), so the direction depends on ab.
def Gap (a b V W G : Int) :=
  ∀ p q : Int, 0 ≤ p → 0 < q →
    ((a*b ≤ 0 ∧ V*W*q*q ≤ p*p) ∨ (0 ≤ a*b ∧ p*p ≤ V*W*q*q)) →
    4*V*W*q ≤ G*G*((a*a*W+b*b*V)*q-2*a*b*p)

def JumpBound :=
  ∀ a b V W G : Int, 0<W → W≤V → 2≤G → b*b≤W → Gap a b V W G →
    4*V*V ≤ G*G*(2*V*((a-b)*(a-b))+4*((V-W)*(V-W)))

private theorem square (z : Int) : 0≤z*z := by
  by_cases p : 0≤z
  · exact Int.mul_nonneg p p
  simpa [Int.neg_mul,Int.mul_neg] using Int.mul_nonneg (by omega : 0 ≤ -z) (by omega : 0 ≤ -z)

local macro "poly" : tactic => `(tactic| (
  simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_one,Int.one_mul,
    Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] at *
  simp only [← Int.mul_assoc] at *
  omega))

theorem jump : JumpBound := by
  intro a b V W G pw le pg hb gap
  let t := V-W
  let d := a-b
  have pv : 0<V := by omega
  have pt : 0≤t := by unfold t;omega
  have ps := square t
  have pd := square d
  have gg := square G
  have hh := Int.mul_nonneg (Int.le_of_lt pv) pd
  change 4*V*V ≤ G*G*(2*V*(d*d)+4*(t*t))
  by_cases big : V≤2*t
  · have s := Int.mul_self_le_mul_self (Int.le_of_lt pv) big
    have u := Int.mul_self_le_mul_self (by decide : (0:Int)≤2) pg
    have p := Int.mul_le_mul_of_nonneg_right u ps
    rw [show 2*t*(2*t)=4*(t*t) by rw [show (4:Int)=2*2 by decide]; ac_rfl] at s
    have q : V*V ≤ G*G*(t*t) := by omega
    have r := Int.mul_nonneg gg hh
    rw [Int.mul_add,Int.mul_assoc 2 V,Int.mul_left_comm (G*G) 2,Int.mul_left_comm (G*G) 4,
      Int.mul_assoc 4 V V]
    omega
  have small : V≤2*W := by unfold t at big;omega
  -- Complete the square in the mixed term.
  have cross : -(b*d*t) ≤ W*(d*d)+t*t := by
    have h := Int.mul_le_mul_of_nonneg_right hb pd
    have p := square (b*d+t)
    have pos := Int.mul_nonneg (Int.le_of_lt pw) pd
    rw [show (b*d+t)*(b*d+t) = b*b*(d*d)+2*(b*d*t)+t*t by
      rw [Int.add_mul,Int.mul_add,Int.mul_add,show (2:Int)=1+1 by decide,Int.add_mul,Int.one_mul]
      ac_rfl] at p
    omega
  have mix : -(V*(b*d*t)) ≤ V*(W*(d*d))+2*W*(t*t) := by
    have h := Int.mul_le_mul_of_nonneg_left cross (Int.le_of_lt pv)
    rw [Int.mul_neg,Int.mul_add] at h
    have := Int.mul_le_mul_of_nonneg_right small ps
    omega
  apply Int.le_of_mul_le_mul_right _ pw
  rw [show 4*V*V*W=4*V*W*V by ac_rfl,Int.mul_assoc (G*G)]
  by_cases sign : a*b≤0
  · have sq : V*W*2*2 ≤ (V+W)*(V+W) := by have := square (V-W);poly
    have h := gap (V+W) 2 (by omega) (by decide) (Or.inl ⟨sign,sq⟩)
    have e : (a*a*W+b*b*V)*2-2*a*b*(V+W) = 2*(W*(d*d)-b*d*t) := by
      unfold d t;poly
    rw [e,Int.mul_left_comm (G*G) 2,Int.mul_comm _ 2] at h
    have l := Int.le_of_mul_le_mul_left h (by decide : (0:Int)<2)
    have u := Int.mul_le_mul_of_nonneg_right l (Int.le_of_lt pv)
    rw [Int.mul_assoc (G*G)] at u
    apply Int.le_trans u
    apply Int.mul_le_mul_of_nonneg_left _ gg
    have pos := Int.mul_nonneg (Int.le_of_lt pw) ps
    have pos' := Int.mul_nonneg (Int.le_of_lt pw) hh
    poly
  · let p := W*(V+V+t)
    have spp : p*p ≤ V*W*(2*V)*(2*V) := by
      have h := Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt pw) ps)
        (show 0≤4*V-W by omega)
      unfold p; unfold t at *;poly
    have h := gap p (2*V) (Int.mul_nonneg (by omega) (by omega)) (by omega)
      (Or.inr ⟨by omega,spp⟩)
    have e : (a*a*W+b*b*V)*(2*V)-2*a*b*p =
        2*(V*W*(d*d)+b*b*(t*t)-W*(b*d*t)) := by unfold p d t;poly
    rw [e,Int.mul_left_comm (G*G) 2,Int.mul_left_comm (4*V*W) 2] at h
    apply Int.le_trans (Int.le_of_mul_le_mul_left h (by decide : (0:Int)<2))
    apply Int.mul_le_mul_of_nonneg_left _ gg
    have s := Int.mul_le_mul_of_nonneg_left cross (Int.le_of_lt pw)
    rw [Int.mul_neg,Int.mul_add] at s
    have y := Int.mul_le_mul_of_nonneg_right hb ps
    have z := Int.mul_le_mul_of_nonneg_left
      (Int.mul_le_mul_of_nonneg_right le pd) (Int.le_of_lt pw)
    have pos := Int.mul_nonneg (Int.le_of_lt pw) ps
    poly

end PearsonEdge
#print axioms PearsonEdge.jump
