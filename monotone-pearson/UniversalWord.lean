import UniversalHard
namespace TripleSearch.Universal
open BlockError Coherent CorrelationKernel MarginRaw PatternBound Trace

def obeys (x y b : Seq) (n M : Nat) (C Y : Int) :=
  ∀ i, i<M → (b i=1 → C+Y≤product x y n i) ∧ (b i= -1 → product x y n i≤C-Y)

/-- One binary word obstructs every text, across all template budgets.
The signed product margin is measured relative to any common offset C. -/
theorem hardWord (j L h : Nat) (R T : Int) (rp : 0≤R) (tp : 0≤T)
    (pay : 192*(R*R)≤(L:Int)*T) :
    let m := (2:Nat)^j
    let D := L+L+h+h
    let N := m+D+m
    let M := N+(h+h)
    let E := 2*(m:Int)
    let P := E*((N+D:Nat):Int)
    let A := (h:Int)*(h*E-E)
    0≤A → (h:Int)*P≤R*R →
    ∃ b : Seq, signs b ∧ ∀ x y n k C Y, signs x → Ledger.AP y n k → 0≤Y →
      obeys x y b n M C Y →
      2*((Y*A)*(Y*A))≤scale h*(k*(P+2*T)+P)*energy y n := by
  intro m D N M E P A ap price
  obtain ⟨f,zero,lo,u⟩ := hard j L h R T rp tp pay price
  let b : Seq := fun i => if f i<0 then -1 else 1
  refine ⟨b,?_,?_⟩
  · intro i;unfold b;split <;> omega
  intro x y n k C Y sx parts yp ok
  have e : Y*area f M ≤ contrast x y f n M := by
    apply force (product x y n) f M Y C zero
    intro i hi
    exact ⟨fun pos => (ok i hi).1 (by unfold b;rw [if_neg (by omega)]),
      fun neg => (ok i hi).2 (by unfold b;rw [if_pos neg])⟩
  have q := Int.le_trans (Int.mul_le_mul_of_nonneg_left lo yp) e
  have v := Int.mul_nonneg yp ap
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_left
    (Int.mul_le_mul q q v (Int.le_trans v q)) (show (0:Int)≤2 by decide))
    (u x y n k sx parts)

#print axioms hardWord
end TripleSearch.Universal
