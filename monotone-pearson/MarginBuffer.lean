import MarginGap
import PearsonGate

/-! From a symmetric perturbation certificate to a quantitative
    correlation gap. All inequalities use integer covariance units. -/
namespace MarginBuffer
open PearsonGate MarginGap

private theorem squareLe {x y : Int} (ny : 0≤y) (h : x*x≤y*y) : x≤y := by
  apply Int.le_of_not_gt
  intro gt
  have first := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt gt) ny
  have second := Int.mul_lt_mul_of_pos_right gt (show 0<x by omega)
  omega

private theorem together {x y a b V : Int} (ap : 0<a) (bp : 0<b) (yp : 0<y)
    (vp : 0<V) (first : x*x*V<a*a) (last : y*y*V≤b*b) :
    (x+y)*(x+y)*V < (a+b)*(a+b) := by
  have cross : x*y*V≤a*b := by
    apply squareLe (Int.le_of_lt (Int.mul_pos ap bp))
    calc
      _ = x*x*V*(y*y*V) := by ac_rfl
      _ ≤ a*a*(b*b) := Int.mul_le_mul (Int.le_of_lt first) last
        (Int.le_of_lt (Int.mul_pos (Int.mul_pos yp yp) vp)) (Int.le_of_lt (Int.mul_pos ap ap))
      _ = _ := by ac_rfl
  simp only [Int.add_mul,Int.mul_add]
  rw [Int.mul_comm y x,Int.mul_comm b a]
  omega

private theorem six (a b V : Int) :
    36*a*a*V = 36*(a*a*V) ∧ (b*(6: Int))*(b*6)=36*(b*b) := by
  constructor
  · ac_rfl
  · change b*6*(b*6)=(6*6)*(b*b)
    ac_rfl

private theorem scaled (G p q V t : Int) :
    G*G*(p*p*(V*1))=G*p*(G*p)*V ∧ G*G*(q*q*(t*t))=G*q*t*(G*q*t) := by
  constructor
  · rw [Int.mul_one]; ac_rfl
  · ac_rfl

theorem fromPerturb {G p q V C w : Int} (gp : 0<G) (pp : 0≤p) (qp : 0<q)
    (wp : 0<w) (tau : q≤G*p) (vp : 0<V) (bound : V≤(G*w)*(G*w))
    (stable : PearsonGate.passes p q V 1 (C-w) ↔ PearsonGate.passes p q V 1 (C+w)) :
    MarginGap.Gap G p q V (6*C) := by
  have base := Int.mul_nonneg (Int.le_of_lt gp) pp
  have gq := Int.mul_pos gp qp
  have wq := Int.mul_pos gq wp
  have tail : q*q*V≤G*q*w*(G*q*w) := calc
    _ ≤ q*q*(G*w*(G*w)) := Int.mul_le_mul_of_nonneg_left bound
      (Int.le_of_lt (Int.mul_pos qp qp))
    _ = _ := by ac_rfl
  have sixC : G*q*(6*C)*(G*q*(6*C))=36*(G*q*C*(G*q*C)) := by
    rw [show G*q*(6*C)=G*q*C*6 by ac_rfl]
    exact (six p (G*q*C) V).2
  have gg := Int.mul_pos gp gp
  by_cases hit : passes p q V 1 (C-w)
  · obtain ⟨pos,compare⟩ := hit
    have first := Int.mul_lt_mul_of_pos_left compare gg
    rw [(scaled G p q V (C-w)).1,(scaled G p q V (C-w)).2] at first
    have high := together (Int.mul_pos gq pos) wq qp vp first tail
    rw [←Int.mul_add,show C-w+w=C by omega] at high
    left
    refine ⟨by omega,?_⟩
    rw [sixC,(six (G*p+q) q V).1]
    exact Int.mul_le_mul_of_nonneg_left (Int.le_of_lt high) (by decide)
  · right
    refine ⟨tau,?_⟩
    by_cases cp : 0<C
    · right
      have fail : ¬passes p q V 1 (C+w) := fun h => hit (stable.mpr h)
      have le : q*q*((C+w)*(C+w))≤p*p*(V*1) :=
        Int.le_of_not_gt (fun better => fail ⟨by omega,better⟩)
      have scaledLe := Int.mul_le_mul_of_nonneg_left le (Int.le_of_lt gg)
      rw [(scaled G p q V (C+w)).1,(scaled G p q V (C+w)).2] at scaledLe
      rw [sixC,(six (G*p-q) q V).1]
      apply Int.mul_le_mul_of_nonneg_left _ (by decide)
      apply Int.le_of_not_gt
      intro bad
      have high := together (Int.mul_pos gq cp) wq qp vp bad tail
      rw [←Int.mul_add,show G*p-q+q=G*p by omega] at high
      omega
    · exact Or.inl (by omega)

#print axioms fromPerturb
end MarginBuffer
