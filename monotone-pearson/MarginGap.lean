import LocalDegree

/-! Integer-only stability of a Pearson comparison. The numerator C
    and its perturbation Z are both in units of six times covariance. -/
namespace MarginGap

def test (p q V C : Int) : Bool :=
  decide (0<C) && decide (0<q*q*C*C-36*p*p*V)

def Gap (G p q V C : Int) : Prop :=
  (0<C ∧ 36*(G*p+q)*(G*p+q)*V≤(G*q*C)*(G*q*C)) ∨
  (q≤G*p ∧ (C≤0 ∨ (G*q*C)*(G*q*C)≤36*(G*p-q)*(G*p-q)*V))

private theorem square (x : Int) : 0≤x*x := by
  by_cases h : 0≤x
  · exact Int.mul_nonneg h h
  have h : 0≤ -x := by omega
  simpa only [Int.neg_mul_neg] using Int.mul_nonneg h h

private theorem leSquare {x y : Int} (ny : 0≤y) (h : x*x≤y*y) : x≤y := by
  apply Int.le_of_not_gt
  intro gt
  have first := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt gt) ny
  have second := Int.mul_lt_mul_of_pos_right gt (show 0<x by omega)
  omega

private theorem triangle {A B x y V : Int}
    (xp : 0≤x) (yp : 0<y) (vp : 0<V)
    (lhs : A*A≤36*x*x*V) (rhs : B*B<36*y*y*V) :
    (A+B)*(A+B)<36*(x+y)*(x+y)*V := by
  have nn : 0≤36*x*y*V :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by decide) xp)
      (Int.le_of_lt yp)) (Int.le_of_lt vp)
  have cross : A*B≤36*x*y*V := by
    apply leSquare nn
    have aa := square A
    have bb := square B
    calc
      A*B*(A*B) = A*A*(B*B) := by ac_rfl
      _ ≤ 36*x*x*V*(36*y*y*V) :=
        Int.mul_le_mul lhs (Int.le_of_lt rhs) bb (by omega)
      _ = 36*x*y*V*(36*x*y*V) := by ac_rfl
  simp only [Int.add_mul,Int.mul_add]
  rw [Int.mul_comm B A,show 36*y*x*V=36*x*y*V by ac_rfl]
  omega

private theorem increase {G q V a b x : Int}
    (gp : 0<G) (qp : 0<q) (vp : 0<V) (xp : 0≤x)
    (lo : a≤0 ∨ (G*q*a)*(G*q*a)≤36*x*x*V)
    (err : (G*(a-b))*(G*(a-b))<36*V) (hb : 0<b) :
    (G*q*b)*(G*q*b)<36*(x+q)*(x+q)*V := by
  have bound : (G*q*(b-a))*(G*q*(b-a))<36*q*q*V := calc
    _ = q*q*((G*(a-b))*(G*(a-b))) := by
      rw [show b-a=-(a-b) by omega, Int.mul_neg, Int.neg_mul_neg]
      ac_rfl
    _ < q*q*(36*V) := Int.mul_lt_mul_of_pos_left err (Int.mul_pos qp qp)
    _ = _ := by ac_rfl
  rcases lo with neg|pos
  · have zero : 0*0≤36*x*x*V := by
      rw [Int.zero_mul]
      exact Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by decide) xp) xp)
        (Int.le_of_lt vp)
    have tri := triangle xp qp vp zero bound
    rw [Int.zero_add] at tri
    have le := Int.mul_le_mul_of_nonneg_left (show b≤b-a by omega)
      (Int.le_of_lt (Int.mul_pos gp qp))
    have bp := Int.mul_pos (Int.mul_pos gp qp) hb
    exact Int.lt_of_le_of_lt (Int.mul_le_mul le le (by omega) (by omega)) tri
  · have tri := triangle xp qp vp pos bound
    rwa [← Int.mul_add,show a+(b-a)=b by omega] at tri

private theorem scale (G p q V C : Int) :
    (G*q*C)*(G*q*C)-36*(G*p)*(G*p)*V=G*G*(q*q*C*C-36*p*p*V) := by
  rw [Int.mul_sub]
  congr 1 <;> ac_rfl

theorem sureHit {G p q V C : Int} (gp : 0<G) (qp : 0<q) (vp : 0<V) (pp : 0≤p)
    (hc : 0<C) (high : 36*(G*p+q)*(G*p+q)*V≤(G*q*C)*(G*q*C))
    (z : Int) (tiny : (G*(C-z))*(G*(C-z)) < 36*V) : test p q V z=true := by
  have pos := Int.mul_pos gp gp
  have swap : (G*(z-C))*(G*(z-C)) < 36*V := by
    rwa [show z-C=-(C-z) by omega, Int.mul_neg, Int.neg_mul_neg]
  have no : ¬(z≤0 ∨ (G*q*z)*(G*q*z)≤36*(G*p)*(G*p)*V) := by
    intro fail
    exact Int.not_lt.mpr high (increase gp qp vp
      (Int.mul_nonneg (Int.le_of_lt gp) pp) fail swap hc)
  have hz : 0<z := by omega
  have hit : 0<q*q*z*z-36*p*p*V := by
    apply Int.lt_of_not_ge
    intro weak
    have neg := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt pos) weak
    rw [← scale] at neg
    omega
  simp [test,hz,hit]

theorem sureMiss {G p q V C : Int} (gp : 0<G) (qp : 0<q) (vp : 0<V)
    (side : q≤G*p) (low : C≤0 ∨ (G*q*C)*(G*q*C)≤36*(G*p-q)*(G*p-q)*V)
    (z : Int) (tiny : (G*(C-z))*(G*(C-z)) < 36*V) : test p q V z=false := by
  have pos := Int.mul_pos gp gp
  by_cases hz : 0<z
  · have bound := increase gp qp vp (by omega) low tiny hz
    rw [show G*p-q+q=G*p by omega] at bound
    have miss : ¬(0<q*q*z*z-36*p*p*V) := by
      intro yes
      have eq := Int.mul_pos pos yes
      rw [← scale] at eq
      omega
    simp [test,miss]
  · simp [test,hz]

theorem stable {G p q V C Z : Int} (gp : 0<G) (pp : 0≤p) (qp : 0<q) (vp : 0<V)
    (gap : Gap G p q V C) (err : (G*(C-Z))*(G*(C-Z)) < 36*V) :
    test p q V C = test p q V Z := by
  have zero : (G*(C-C))*(G*(C-C)) < 36*V := by
    rw [Int.sub_self,Int.mul_zero,Int.zero_mul]
    omega
  rcases gap with ⟨hc,high⟩|⟨side,low⟩
  · rw [sureHit gp qp vp pp hc high C zero,sureHit gp qp vp pp hc high Z err]
  rw [sureMiss gp qp vp side low C zero,sureMiss gp qp vp side low Z err]

/-- Strict comparison to -p/q, for positive energy and p>0. -/
def belowZero (p q V C : Int) : Bool :=
  decide (0≤C) || decide (q*q*C*C<36*p*p*V)

theorem flip {G p q V C : Int} (gp : 0<G) (pp : 0≤p) (qp : 0<q) (vp : 0<V)
    (gap : Gap G p q V C) : belowZero p q V (-C)=(!test p q V C) := by
  have err : (G*(C-C))*(G*(C-C))<36*V := by simp; omega
  unfold belowZero
  rw [Int.mul_neg (q*q),Int.neg_mul_neg]
  rcases gap with ⟨hc,high⟩|⟨side,low⟩
  · have ht := sureHit gp qp vp pp hc high C err
    have comp : 36*p*p*V<q*q*C*C := by
      simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ht
      omega
    simp [ht,show ¬0≤ -C by omega,show ¬q*q*C*C<36*p*p*V by omega]
  rw [sureMiss gp qp vp side low C err]
  by_cases hz : 0<C
  · have bound := increase gp qp vp (by omega) low err hz
    rw [show G*p-q+q=G*p by omega] at bound
    have neg : q*q*C*C<36*p*p*V := by
      apply Int.lt_of_not_ge
      intro h
      have v := Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt gp) (Int.le_of_lt gp))
        (show 0≤q*q*C*C-36*p*p*V by omega)
      rw [←scale] at v
      omega
    simp [neg]
  simp [show 0≤-C by omega]

#print axioms flip
#print axioms stable
end MarginGap
