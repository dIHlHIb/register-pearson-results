import PlateauMatch
import PlateauDecode
import ProductBound

namespace Slope
open UniqueSum UniqueSum.Group RegisterLower
variable {t N c r D M m : Nat} {G : Type} [Group G]

private theorem spend {A C b : Nat} (cost : 2*D≤r*t) (size : M≤c*t+1+m)
    (pay : 1*b+(A*r+C*c)*t+C ≤ A*(2*D)+C*M) : b ≤ C*m := by
  have lhs := Nat.mul_le_mul_left A cost
  have rhs := Nat.mul_le_mul_left C size
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_one] at rhs
  rw [Nat.one_mul,Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc C c] at pay
  omega

theorem roomy (hc : 2≤c) (size : M≤c*t+1+m)
    (cost : 2*D≤r*t) (enough : 7*((r+1)*m)+2≤t) :
    Enough t c r D M (2*(c+1)) (2*(r+1)) 1 := by
  intro b bt pay
  have bill := spend cost size pay
  rw [Nat.mul_assoc] at bill
  have aux := Nat.le_mul_of_pos_left m (by omega : 0<r+1)
  refine ⟨by omega,Or.inl ?_⟩
  have bound := Nat.mul_le_mul_left c (show b+b+(b+m+1) ≤ t by omega)
  rw [Nat.mul_add,Nat.mul_add c b b] at bound
  have add := Nat.mul_le_mul_right (b+m+1) hc
  have cap := Nat.mul_le_mul_left c bt
  rw [Nat.mul_sub]
  omega

/-- The excess-state side at a full rectangle. A positive fraction
    of additional states may have zero effect on the minimax radius. -/
theorem plateau (hc : 2≤c) (rect : (r+1)*(c+1)=N+1)
    (enough : 7*((r+1)*m)+2 ≤ t) (size : M≤c*t+1+m)
    (ok : Register.Feasible t N D M) : r*t ≤ 2*D := by
  apply Nat.le_of_not_gt
  intro low
  obtain ⟨G,g,rfl,e,dec,w⟩ := ok
  exact Nat.not_le_of_gt low (restricted w hc rect (tangentStrict hc rect)
    (roomy hc size (Nat.le_of_lt low) enough)).1

/-- A structural stability statement. All but at most 2(r+1)m input
    tables are forced to be translates of one shared-step quantizer. -/
theorem stability {e : Code G} {dec : G → Nat}
    (w : Register.Works t N D e dec) (hc : 2≤c) (rect : (r+1)*(c+1)=N+1)
    (enough : 7*((r+1)*m)+2 ≤ t) (size : (Group.elems (G:=G)).length≤c*t+1+m)
    (cost : 2*D≤r*t) :
    r*t = 2*D ∧ ∃ d : G, Generates d ∧ ∃ good bad : List (Nat → G),
      ((List.range t).map e).Perm (good++bad) ∧ (∀ f∈good, Aligned N r d f) ∧
      bad.length ≤ 2*(r+1)*m := by
  obtain ⟨low,d,gen,g,b,perm,forms,bill⟩ := restricted w hc rect (tangentStrict hc rect)
    (roomy hc size cost enough)
  exact ⟨by omega,d,gen,g,b,perm,forms,spend cost size bill⟩

/-- At the sharp point, the group is cyclic, every input table is forced
    up to its origin and the choice of generator, and the decoder is
    determined on the entire group. -/
theorem rigidity {e : Code G} {dec : G → Nat} (w : Register.Works t N D e dec)
    (ht : 2≤t) (hc : 2≤c) (rect : (r+1)*(c+1)=N+1)
    (size : (Group.elems (G:=G)).length≤c*t+1) (cost : 2*D≤r*t) :
    r*t=2*D ∧ (Group.elems (G:=G)).length=c*t+1 ∧ ∃ d : G, Generates d ∧
      (∀ i, i<t → ∀ x, x≤N → e i x = mul d (x/(r+1))+e i 0) ∧
      (∀ k, k≤c*t → dec (mul d k + msg t e (fun _ => 0)) = (r+1)*k+D) := by
  obtain ⟨eq,d,gen,g,b,perm,forms,len⟩ := stability (m:=0) w hc rect
    (by simp; omega) size cost
  have nil : b=[] := List.eq_nil_of_length_eq_zero (by simpa using len)
  rw [nil,List.append_nil] at perm
  have all (i : Nat) (hi : i<t) : Aligned N r d (e i) :=
    forms (e i) (perm.mem_iff.mp (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩))
  have best := ProductBound.rectangle t N D (r+1) c (by omega) (by omega) rect.symm
    (by rw [Nat.add_sub_cancel,Nat.mul_comm t r]; exact eq.symm)
  have lb := best.2 _ ⟨G,inferInstance,rfl,e,dec,w⟩
  rw [Nat.mul_comm t c] at lb
  exact ⟨eq,by omega,d,gen,all,forcedDecoder w rect eq all⟩

theorem bytePlateau {t D M : Nat} (ht : 2≤t) (cap : 57*M ≤ 406*t+70)
    (ok : Register.Feasible t 255 D M) : 31*t≤2*D := by
  apply Nat.le_of_not_gt
  intro low
  obtain ⟨G,g,rfl,e,dec,w⟩ := ok
  have lim : Enough t 7 31 D g.elems.length 1 4 1 := by
    intro b bt pay
    constructor
    · omega
    · by_cases small : 4*b ≤ g.elems.length
      · right; constructor <;> omega
      · left; omega
  have := (restricted w (by decide : 2≤7) (by decide : (31+1)*(7+1)=255+1)
    priceByte lim).1
  omega

theorem chipPlateau (D M : Nat) (lo : 1793≤M) (hi : M≤1824) :
    Register.Feasible 256 255 D M ↔ 3968≤D := by
  constructor
  · intro ok
    have := bytePlateau (by decide : 2≤256) (by omega) ok
    omega
  · intro err
    exact Register.implements ⟨by omega,_,_,DetUpper.padded_protocol
      256 255 D 256 32 (by decide) (by decide) (by omega) M (by omega)⟩

#print axioms plateau
#print axioms stability
#print axioms rigidity
#print axioms bytePlateau
#print axioms chipPlateau
end Slope
