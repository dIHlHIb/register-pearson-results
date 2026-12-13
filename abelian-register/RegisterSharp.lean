import Register

/-! Two integral refinements of the deterministic register lower bound. -/
namespace RegisterSharp
open Counting RegisterLower UniqueSum

private theorem certificate (t n D M : Nat) (h : Register.Feasible t n D M) :
    ∃ z gap q : Inputs, Fits t n z ∧ t*n ≤ count t z + 2*D ∧
      count t gap ≤ 2*D ∧ count t q ≤ M-1 ∧
      ∀ i, i<t → z i ≤ q i*(gap i+1) := by
  obtain ⟨G,g,rfl,e,d,w⟩ := h
  have c := Register.collision w
  obtain ⟨z,fit,minimal,spread⟩ := minimum t n D e c
  obtain ⟨gap,spend,loc⟩ := gapBudget t n D e c
  have paid := budget t e z minimal
  have r := bound (Region t e z)
  refine ⟨z,gap,fun i => cost (e i) (z i),fit,spread,spend,by omega,?_⟩
  exact fun i hi => pay (e i) (z i) (gap i) (sep _ _ _ minimal i hi)
    (fun x y hx => loc i x y (Nat.le_trans hx (fit i hi)))

theorem smooth (t n D M : Nat) (ht : 0<t) (h : Register.Feasible t n D M) :
    4*t*(t*n-2*D) ≤ 4*(M-1)*(t+2*D)+t*(t*n) := by
  obtain ⟨z,gap,q,fit,spread,spend,capacity,unit⟩ := certificate _ _ _ _ h
  let b := t+2*D
  have hb : 0<b := by unfold b; omega
  have point := Counting.mono t _ _ (fun i hi => localAM b t n (z i)
    (gap i+1) (q i) (fit i hi) (unit i hi))
  rw [Counting.scale,Counting.add,Counting.scale,Counting.scale,
    Counting.add,Counting.const,Nat.mul_one] at point
  have us := Nat.mul_le_mul_left (t*t*n) (show count t gap+t ≤ b by unfold b; omega)
  have left : 4*t*count t z ≤ 4*count t q*b + t*(t*n) := by
    apply Nat.le_of_mul_le_mul_right _ hb
    rw [Nat.add_mul,show 4*t*count t z*b = 4*b*t*count t z by ac_rfl,
      show 4*count t q*b*b = 4*b*b*count t q by ac_rfl,← Nat.mul_assoc t t]
    omega
  have low := Nat.mul_le_mul_left (4*t) (show t*n-2*D ≤ count t z by omega)
  have high := Nat.mul_le_mul_right b (Nat.mul_le_mul_left 4 capacity)
  change _ ≤ 4*(M-1)*b+t*(t*n)
  omega

private theorem singleNarrow (z n q k g : Nat) (hg : 0<g) (hn : n<4*g)
    (fit : z ≤ n) (unit : z ≤ q*(k+1)) : z ≤ q*g+k := by
  by_cases small : k<g
  · have h := Nat.mul_le_mul_left q (show k+1 ≤ g by omega)
    omega
  by_cases zero : q=0
  · subst q; simp at unit; omega
  by_cases one : q=1
  · subst q; simp at unit ⊢
    exact Nat.le_trans unit (by simpa [Nat.add_comm] using Nat.add_le_add_left hg k)
  by_cases two : q=2
  · subst q
    by_cases a : k ≤ 2*g-2 <;> omega
  have h := Nat.mul_le_mul_right g (show 3 ≤ q by omega)
  omega

theorem narrow (t n D M g : Nat) (ht : 0<t) (h : Register.Feasible t n D M)
    (hg : 0<g) (hn : n<4*g) : t*n ≤ (M-1)*g + 4*D := by
  by_cases tz : t=0
  · exact False.elim (Nat.lt_irrefl 0 (tz ▸ ht))
  obtain ⟨z,gap,q,fit,spread,spend,capacity,unit⟩ := certificate _ _ _ _ h
  have summed := Counting.mono t z (fun i => g*q i+gap i) (fun i hi => by
    dsimp only
    rw [Nat.mul_comm g]
    exact singleNarrow _ n _ _ g hg hn (fit i hi) (unit i hi))
  rw [Counting.add,Counting.scale] at summed
  have cap := Nat.mul_le_mul_left g capacity
  rw [Nat.mul_comm (M-1)]
  omega

#print axioms smooth
#print axioms narrow
end RegisterSharp
