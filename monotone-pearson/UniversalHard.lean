import UniversalMass
namespace TripleSearch.Universal
open BlockError Coherent CorrelationKernel MarginRaw PatternBound Trace

/-- The filter comes before all inputs. Hence its signs specify a single
word which is hard against every choice of text and template. -/
theorem hard (j L h : Nat) (R T : Int) (rp : 0≤R) (tp : 0≤T)
    (pay : 192*(R*R)≤(L:Int)*T) :
    let m := (2:Nat)^j
    let D := L+L+h+h
    let N := m+D+m
    let M := N+(h+h)
    let E := 2*(m:Int)
    let P := E*((N+D:Nat):Int)
    (h:Int)*P≤R*R →
    ∃ f : Seq, total M f=0 ∧ (h:Int)*(h*E-E)≤area f M ∧
      ∀ x y n k, signs x → Ledger.AP y n k →
        let u := contrast x y f n M
        2*(u*u)≤scale h*(k*(P+2*T)+P)*energy y n := by
  intro m D N M E P price
  obtain ⟨w,z,b⟩ := zone j D
  refine ⟨mask w N h,zeroMass w N h,lower z (by unfold D;omega) b,?_⟩
  intro x y n k sx ap
  dsimp only
  rw [dual]
  unfold M
  rw [applyRow]
  have ep : 0≤E := Int.mul_nonneg (by decide) (Int.ofNat_nonneg _)
  exact highPrice (localEnergy sx z ep) rp price tp pay ap

theorem force (v f : Seq) (M : Nat) (Y C : Int)
    (zero : total M f=0) (ord : ∀ i, i<M →
      (0<f i → C+Y≤v i) ∧ (f i<0 → v i≤C-Y)) :
    Y*area f M ≤ inner f v M := by
  have b := mono M (fun i => Y*mag (f i)+C*f i) (fun i => f i*v i) (by
    intro i hi
    change Y*mag (f i)+C*f i≤f i*v i
    rcases Int.lt_trichotomy (f i) 0 with g|g|g
    · have a := Int.mul_le_mul_of_nonneg_left ((ord i hi).2 g) (show 0≤ -f i by omega)
      rw [Int.neg_mul,Int.neg_mul,Int.mul_sub,Int.mul_comm (f i) C,Int.mul_comm (f i) Y] at a
      rw [mag,if_pos g,Int.mul_neg];omega
    · simp [g,mag]
    · have a := Int.mul_le_mul_of_nonneg_right ((ord i hi).1 g) (Int.le_of_lt g)
      rw [Int.add_mul,Int.mul_comm (v i)] at a
      rw [mag,if_neg (by omega)];omega)
  rw [Carrier.add,PatternBound.left,PatternBound.left,zero,Int.mul_zero,Int.add_zero] at b
  exact b

#print axioms hard
#print axioms force
end TripleSearch.Universal
