import Std

/-! Exact integer Pearson numerators on finite windows. An index list may
    be any translated integer interval, or any other finite sample set. -/
namespace PearsonGate

def total (idx : List Int) (f : Int → Int) : Int := (idx.map f).sum

def cov (idx : List Int) (f g : Int → Int) : Int :=
  (idx.length : Int) * total idx (fun i => f i * g i) - total idx f * total idx g

def moments (idx : List Int) (u : Int → Int) : Prop :=
  total idx u = 0 ∧ total idx (fun i => i * u i) = 0

def ramp (s b i : Int) : Int := s*i+b

private theorem sum_add (idx : List Int) (f g : Int → Int) :
    total idx (fun i => f i + g i) = total idx f + total idx g := by
  induction idx with
  | nil => simp [total]
  | cons i idx ih =>
    simp only [total, List.map_cons, List.sum_cons] at *
    omega

private theorem sum_scale (idx : List Int) (c : Int) (f : Int → Int) :
    total idx (fun i => c * f i) = c * total idx f := by
  induction idx with
  | nil => simp [total]
  | cons i idx ih =>
    simp only [total, List.map_cons, List.sum_cons, Int.mul_add] at *
    omega

private theorem sum_const (idx : List Int) (c : Int) :
    total idx (fun _ => c) = (idx.length : Int) * c := by
  induction idx with
  | nil => simp [total]
  | cons i idx ih =>
    simp only [total, List.map_cons, List.sum_cons, List.length_cons, Int.natCast_succ,
      Int.add_mul, Int.one_mul] at *
    omega

private theorem cov_symm (idx : List Int) (f g : Int → Int) : cov idx f g = cov idx g f := by
  unfold cov
  rw [show (fun i => f i * g i) = (fun i => g i * f i) by funext i; exact Int.mul_comm _ _,
    Int.mul_comm (total idx f) (total idx g)]

private theorem cov_add_l (idx : List Int) (f g h : Int → Int) :
    cov idx (fun i => f i + g i) h = cov idx f h + cov idx g h := by
  unfold cov
  simp only [Int.add_mul, sum_add, Int.mul_add]
  omega

private theorem cov_add_r (idx : List Int) (f g h : Int → Int) :
    cov idx f (fun i => g i + h i) = cov idx f g + cov idx f h := by
  rw [cov_symm idx f, cov_add_l, cov_symm idx g f, cov_symm idx h f]

private theorem cov_const (idx : List Int) (c : Int) (f : Int → Int) :
    cov idx (fun _ => c) f = 0 := by
  simp only [cov, sum_const, sum_scale, Int.mul_assoc, Int.sub_self]

private theorem cov_ramps (idx : List Int) (s b c : Int) :
    cov idx (ramp s b) (ramp s c) = cov idx (fun i => s*i) (fun i => s*i) := by
  change cov idx (fun i => s*i+b) (fun i => s*i+c) = _
  rw [cov_add_l, cov_const, Int.add_zero, cov_add_r,
    cov_symm idx (fun i => s*i) (fun _ => c), cov_const, Int.add_zero]

private theorem cov_ramp_error (idx : List Int) (s b : Int) (u : Int → Int)
    (hu : moments idx u) : cov idx (ramp s b) u = 0 := by
  obtain ⟨mass, first⟩ := hu
  simp only [cov, ramp, Int.add_mul, Int.mul_assoc, sum_add, sum_scale, mass, first,
    Int.mul_zero, Int.add_zero, Int.sub_zero]

/-- Both offsets are arbitrary, so the two ramps may use different origins. -/
theorem covariance (idx : List Int) (s b c : Int) (u v : Int → Int)
    (hu : moments idx u) (hv : moments idx v) :
    cov idx (fun i => ramp s b i + u i) (fun i => ramp s c i + v i) =
      cov idx (fun i => s*i) (fun i => s*i) + (idx.length : Int)*total idx (fun i => u i*v i) := by
  rw [cov_add_l, cov_add_r, cov_add_r, cov_ramps, cov_ramp_error idx s b v hv,
    cov_symm idx u (ramp s c), cov_ramp_error idx s c u hu]
  simp only [cov, hu.1, Int.zero_mul, Int.sub_zero, Int.add_zero, Int.zero_add]

/-- Joint covariance and both variance numerators for slope four. -/
theorem pearson (idx : List Int) (b c : Int) (u v : Int → Int)
    (hu : moments idx u) (hv : moments idx v) :
    let x := fun i => 4*i+b+u i
    let y := fun i => 4*i+c+v i
    let V := cov idx (fun i => 4*i) (fun i => 4*i)
    let W := (idx.length : Int)
    cov idx x y = V+W*total idx (fun i => u i*v i) ∧
    cov idx x x = V+W*total idx (fun i => u i*u i) ∧
    cov idx y y = V+W*total idx (fun i => v i*v i) :=
  ⟨covariance idx 4 b c u v hu hv, covariance idx 4 b b u u hu hu,
   covariance idx 4 c c v v hv hv⟩

/-- Strict positive correlation threshold, after clearing the square root.
    For the Pearson interpretation use A,B>0, q>0 and p≥0. -/
def passes (p q A B c : Int) : Prop := 0<c ∧ (p*p)*(A*B) < (q*q)*(c*c)

private theorem square_nonneg (x : Int) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  have := Int.mul_nonneg (show 0 ≤ -x by omega) (show 0 ≤ -x by omega)
  rwa [Int.neg_mul_neg] at this

private theorem square_mono (x y : Int) (hx : 0 ≤ x) (hxy : x ≤ y) : x*x ≤ y*y := by
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_left hxy hx)
    (Int.mul_le_mul_of_nonneg_right hxy (by omega))

/-- A strict upper bracket and inclusive lower bracket exactly classify
    separated covariance numerators. Equality at the lower endpoint fails. -/
theorem gate (p q A B C d z : Int) (hd : 0<d)
    (low : (q*q)*(C*C) ≤ (p*p)*(A*B))
    (high : (p*p)*(A*B) < (q*q)*((C+d)*(C+d)))
    (gap : z ≤ C ∨ C+d ≤ z) : passes p q A B z ↔ C+d ≤ z := by
  have qq := square_nonneg q
  have pos : 0 < C+d := by
    by_cases hp : 0 < C+d
    · exact hp
    have sq := square_mono (-(C+d)) (-C) (by omega) (by omega)
    simp only [Int.neg_mul_neg] at sq
    have := Int.mul_le_mul_of_nonneg_left sq qq
    omega
  constructor
  · rintro ⟨hz, yes⟩
    rcases gap with small | large
    · have := Int.mul_le_mul_of_nonneg_left (square_mono z C (by omega) small) qq
      omega
    · exact large
  · intro large
    have := Int.mul_le_mul_of_nonneg_left (square_mono (C+d) z (by omega) large) qq
    exact ⟨by omega, by omega⟩

theorem gate_four (p q A B C z : Int)
    (low : (q*q)*(C*C) ≤ (p*p)*(A*B))
    (high : (p*p)*(A*B) < (q*q)*((C+4)*(C+4)))
    (gap : z ≤ C ∨ C+4 ≤ z) : passes p q A B z ↔ C+4 ≤ z :=
  gate p q A B C 4 z (by decide) low high gap

#print axioms covariance
#print axioms pearson
#print axioms gate
#print axioms gate_four
end PearsonGate
