import Std

namespace RampEnergy

def mass (a d : Int) : Nat → Int
  | 0 => 0
  | k+1 => mass a d k + (a+(k:Int)*d)*(a+(k:Int)*d)

theorem sqn (x : Int) : 0 ≤ x*x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have := Int.mul_nonneg (show 0 ≤ -x by omega) (show 0 ≤ -x by omega)
    simpa [Int.neg_mul, Int.mul_neg] using this

theorem hz (x y : Int) (h : y = x+x) : 12*(x*x) = 3*(y*y) := by
  subst h
  simp only [Int.add_mul, Int.mul_add] <;> omega

theorem hzK (K x y : Int) (h : y = x+x) : 12*(K*(x*x)) = 3*(K*(y*y)) := by
  subst h
  simp only [Int.add_mul, Int.mul_add] <;> omega

theorem rels (K w d c : Int) (hw : w = K*d) :
    w*w = K*(w*d) ∧ w*d = K*(d*d) ∧ c*w = K*(c*d) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← Int.mul_assoc, Int.mul_comm K w, Int.mul_assoc, ← hw]
  · rw [hw, Int.mul_assoc]
  · rw [hw]; exact Int.mul_left_comm _ _ _

theorem main (a d : Int) : ∀ k : Nat, ∀ K w c : Int, K = (k:Int) → w = K*d →
    c = 2*a+w-d → 12*mass a d k = 3*(K*(c*c)) + K*(w*w) - w*d := by
  intro k
  induction k with
  | zero =>
    intro K w c hK hw hc
    have hK0 : K = 0 := by omega
    subst hK0
    rw [Int.zero_mul] at hw
    subst hw
    simp [mass]
  | succ k ih =>
    intro K w c hK hw hc
    obtain ⟨w0, hw0⟩ : ∃ w0 : Int, w0 = (k:Int)*d := ⟨_, rfl⟩
    obtain ⟨c0, hc0⟩ : ∃ c0 : Int, c0 = 2*a+w0-d := ⟨_, rfl⟩
    have ih' := ih (k:Int) w0 c0 rfl hw0 hc0
    obtain ⟨h1, h2, h3⟩ := rels (k:Int) w0 d c0 hw0
    have hK' : K = (k:Int)+1 := by omega
    have hw' : w = w0 + d := by rw [hw, hK', Int.add_mul, Int.one_mul, hw0]
    have hc' : c = c0 + d := by omega
    have hz1 := hz (a+w0) (c0+d+w0) (by omega)
    subst hK'
    subst hw'
    subst hc'
    show 12*(mass a d k + (a+(k:Int)*d)*(a+(k:Int)*d)) = _
    rw [← hw0]
    generalize (a+w0)*(a+w0) = Z at hz1 ⊢
    simp only [Int.mul_add, Int.add_mul, Int.one_mul, Int.mul_comm d c0,
      Int.mul_comm d w0, Int.mul_comm w0 c0] at hz1 ⊢
    omega

theorem key (a d K w c M : Int) (hK : 1 ≤ K) (hw : w = K*d) (hc : c = 2*a+w-d)
    (hM : 12*M = 3*(K*(c*c)) + K*(w*w) - w*d) :
    K*(a*a) ≤ 4*M ∧ (2 ≤ K → K*K*K*d*d ≤ 16*M) := by
  obtain ⟨h1, h2, _⟩ := rels K w d c hw
  have hdd : 0 ≤ d*d := sqn d
  have hA : 0 ≤ K*(c*c) := Int.mul_nonneg (by omega) (sqn c)
  have hT : 0 ≤ w*d := by rw [h2]; exact Int.mul_nonneg (by omega) hdd
  have N2 : 0 ≤ (K-1)*(w*d) := Int.mul_nonneg (by omega) hT
  have N1 : 0 ≤ K*((c+c+c+(w-d))*(c+c+c+(w-d))) :=
    Int.mul_nonneg (by omega) (sqn _)
  have hKa := hzK K a (c-(w-d)) (by omega)
  constructor
  · simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.one_mul,
      Int.mul_comm d c, Int.mul_comm d w, Int.mul_comm w c] at hKa N1 N2
    omega
  · intro h2K
    have e3 : K*K*K*d*d = K*(K*(K*(d*d))) := by simp only [Int.mul_assoc]
    have hKK : 2*2 ≤ K*K := Int.mul_le_mul h2K h2K (by omega) (by omega)
    have N : 0 ≤ (K*K-4)*(K*(d*d)) :=
      Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) hdd)
    rw [h1, h2] at hM
    simp only [Int.sub_mul, Int.mul_assoc] at N
    rw [e3]
    omega

theorem ramp_mass_a (a d : Int) (l : Nat) : (l:Int)*a*a ≤ 4*mass a d l := by
  rcases Nat.eq_zero_or_pos l with h | h
  · subst h; simp [mass]
  · have hM := main a d l (l:Int) ((l:Int)*d) (2*a+(l:Int)*d-d) rfl rfl rfl
    have := (key a d (l:Int) ((l:Int)*d) (2*a+(l:Int)*d-d) (mass a d l)
      (by omega) rfl rfl hM).1
    rw [Int.mul_assoc]; exact this

theorem ramp_mass_d (a d : Int) (l : Nat) (hl : 2 ≤ l) :
    (l:Int)*l*l*d*d ≤ 16*mass a d l := by
  have hM := main a d l (l:Int) ((l:Int)*d) (2*a+(l:Int)*d-d) rfl rfl rfl
  exact (key a d (l:Int) ((l:Int)*d) (2*a+(l:Int)*d-d) (mass a d l)
    (by omega) rfl rfl hM).2 (by omega)

end RampEnergy

#print axioms RampEnergy.ramp_mass_a
#print axioms RampEnergy.ramp_mass_d
