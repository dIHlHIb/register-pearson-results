import CornerPrice
import CornerBudget
import CornerUpper
import CornerSelect

/-! Low-deficit law at arbitrary supported corners of the per-input
    price curve. No restriction on the group or decoder in the converse. -/
namespace Slope.Corner
open UniqueSum UniqueSum.Group
variable {N t k M D : Nat}

theorem atZero (p : Corner N) (cap : M≤p.c*t+1) (ok : Register.Feasible t N D M) :
    p.r*t ≤ 2*D := by
  have base := Sharp.price t N D M p.b p.a p.P ok (fun j hj => by
    rw [Nat.add_comm]; exact p.support j hj)
  have size := Nat.mul_le_mul_left p.b (by omega : M-1 ≤ p.c*t)
  rw [Nat.mul_comm t,P,Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc] at base
  exact Nat.le_of_mul_le_mul_left (by omega : p.a*(p.r*t) ≤ p.a*(2*D)) p.apos

theorem withCharges (p : Corner N) {A C P J H K U V : Nat}
    (dense : Dual.Charge N A C P (fun j => J*j))
    (many : Dual.Charge N U V K (Dual.steps p.c H))
    (pos : 0<H) (two : 2≤(p.c-1)*k)
    (budget : 2*(A*(2*D)+C*M) + J*M < 2*(P*t+C+J))
    (room : U*(2*D)+V*M+H*((p.c-1)*k) ≤ K*t+V+H-1)
    (cap : M≤p.c*t+1-k) (ok : Register.Feasible t N D M) :
    p.r*t + p.jump*k ≤ 2*D := by
  have nz := Register.nonempty ok
  obtain ⟨G,g,size,l,len,safe,v,r⟩ := witness ok
  obtain ⟨d,w,h,small,room⟩ := Dual.lift safe r size dense many pos two
    (by rwa [len]) (by rwa [len])
  have z := p.lower h (by rw [len]; omega : w+k≤p.c*l.length) v room
  rwa [len] at z

theorem converse (p : Corner N) {K : Nat} (lev : 3≤p.c) (big : 2*N+2≤K*p.b)
    (zone : p.band K t k) (cap : M≤p.c*t+1-k) (ok : Register.Feasible t N D M) :
    p.r*t+p.jump*k ≤ 2*D := by
  have nz := Register.nonempty ok
  by_cases zero : k=0
  · subst k; simpa using p.atZero cap ok
  apply Nat.le_of_not_gt
  intro low
  have count : 2≤(p.c-1)*k := Nat.le_trans (by omega : 2≤p.c-1)
    (Nat.le_mul_of_pos_right _ (by omega))
  obtain ⟨u,v⟩ := p.tests (by omega : 0<K*p.b) (Nat.le_of_lt low)
    (by omega : M+k≤p.c*t+1) zone
  exact Nat.not_le_of_gt low (p.withCharges (p.denseCert K big) (p.stepsCert lev K big)
    (by omega) count u v cap ok)

theorem exactInBand (p : Corner N) {K : Nat} (lev : 3≤p.c)
    (big : 2*N+2≤K*p.b) (zone : p.band K t k) (hk : k≤t) :
    Register.Feasible t N D (p.c*t+1-k) ↔ p.r*t+p.jump*k ≤ 2*D :=
  ⟨fun ok => p.converse lev big zone (Nat.le_refl _) ok,
   fun h => p.upper hk (Nat.le_refl _) h⟩

/-- For any such support line with c≥3 there is an explicit constant
    independent of t. Thus the interval in k grows linearly with t. -/
theorem uniform (p : Corner N) (levels : 3≤p.c)
    (size : p.denominator (2*N+2)*k ≤ t) :
    Register.Feasible t N D (p.c*t+1-k) ↔ p.r*t+p.jump*k ≤ 2*D := by
  have big := Nat.le_mul_of_pos_right (2*N+2) p.bpos
  have pos : 0 < p.denominator (2*N+2) := by unfold denominator; omega
  have hk := Nat.le_trans (Nat.le_mul_of_pos_left k pos) size
  exact p.exactInBand (by omega) big (p.largeBand levels size) hk

/-- In particular, arbitrarily large full alphabets admit a sharp
    linear response to state removal. -/
theorem rectangles (c g : Nat) (hc : 3≤c) (hg : 1≤g)
    (size : (rectangle c g (by omega) hg).denominator (2*(g*(c+1)-1)+2)*k ≤ t) :
    Register.Feasible t (g*(c+1)-1) D (c*t+1-k) ↔ (g-1)*t+g*k ≤ 2*D :=
  uniform (rectangle c g (by omega) hg) hc size

#print axioms atZero
#print axioms withCharges
#print axioms converse
#print axioms exactInBand
#print axioms uniform
#print axioms rectangles
end Slope.Corner
