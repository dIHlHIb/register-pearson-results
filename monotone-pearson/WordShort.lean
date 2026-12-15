import TripleMonotone
namespace TripleSearch

/-- If the first moment is affine in the length, a long piece is dominated
by a lottery on lengths m,2m. Energies have a common integer square scale. -/
theorem splitFive (a b : Int) : 4*((b-a)*(b-a)) ≤ 20*(a*a)+5*(b*b) := by
  have t := RampEnergy.sqn (4*a+b)
  simp only [Int.sub_mul,Int.mul_sub,Int.mul_add,Int.add_mul,Int.mul_assoc,
    Int.mul_comm b a,Int.mul_left_comm a 4,Int.mul_left_comm b 4] at t ⊢
  omega

private theorem scaled {m L u a C : Int} (h : 0≤u) (p : u≤L)
    (e : 3*(a*a)≤m*C) :
    3*((u*a)*(u*a)) ≤ L*L*(m*C) := by
  have q := Int.mul_le_mul_of_nonneg_right (Int.mul_self_le_mul_self h p) (RampEnergy.sqn a)
  have d := Int.mul_le_mul_of_nonneg_left e (RampEnergy.sqn L)
  rw [show u*a*(u*a)=u*u*(a*a) by ac_rfl,show L*L*(3*(a*a))=3*(L*L*(a*a)) by ac_rfl] at *
  omega

theorem longSlope {m L t a b c d : Int} (pos : 0<m) (big : 32*m≤L)
    (aff : m*t=(L-m)*b-(L-2*m)*a)
    (left : 3*(a*a)≤m*(m*m*c))
    (right : 3*(b*b)≤m*(m*m*(8*d))) :
    3*(t*t) ≤ 10*(m*(L*L)*(c+d)) := by
  have u := scaled (L:=L) (u:=L-2*m) (by omega) (by omega) left
  have v := scaled (L:=L) (u:=L-m) (by omega) (by omega) right
  have := RampEnergy.sqn ((L-2*m)*a)
  have g := splitFive ((L-2*m)*a) ((L-m)*b)
  rw [←aff] at g
  apply Int.le_of_mul_le_mul_left _ (Int.mul_pos pos pos)
  rw [Int.mul_add _ c,Int.mul_add 10,
    show m*m*(3*(t*t))=3*((m*t)*(m*t)) by ac_rfl,
    Int.mul_add,
    show m*m*(10*(m*(L*L)*c))=10*(L*L*(m*(m*m*c))) by ac_rfl,
    show m*m*(10*(m*(L*L)*d))=10*(L*L*(m*(m*m*d))) by ac_rfl]
  rw [show L*L*(m*(m*m*(8*d)))=8*(L*L*(m*(m*m*d))) by ac_rfl] at v
  omega

theorem shortening {m L s t a b c d : Int} (pos : 0<m) (big : 32*m≤L)
    (aff : m*t=(L-m)*b-(L-2*m)*a)
    (left : 3*(a*a)≤m*(m*m*c))
    (right : 3*(b*b)≤m*(m*m*(8*d)))
    (cost : s*s≤m*(c+d)) (h : 0≤c+d) :
    2*(s*s*(L*L-1)+3*(t*t)) ≤ (c+d)*L*(L*L-1) := by
  have u := longSlope pos big aff left right
  have v := Int.mul_le_mul_of_nonneg_right cost (RampEnergy.sqn L)
  rw [show m*(c+d)*(L*L)=m*(L*L)*(c+d) by ac_rfl] at v
  have coef : 22*(m*(L*L)) ≤ L*(L*L-1) := by
    have a := Int.mul_le_mul_of_nonneg_right (show 22*m≤L-1 by omega) (RampEnergy.sqn L)
    have b := Int.mul_le_mul_of_nonneg_left (show 1≤L by omega) (show 0≤L by omega)
    rw [Int.sub_mul,Int.one_mul,Int.mul_assoc 22] at a
    rw [Int.mul_one] at b
    rw [Int.mul_sub,Int.mul_one]; omega
  have z := Int.mul_le_mul_of_nonneg_right coef h
  rw [Int.mul_assoc 22,show L*(L*L-1)*(c+d)=(c+d)*L*(L*L-1) by ac_rfl] at z
  have := RampEnergy.sqn s
  rw [Int.mul_sub (s*s),Int.mul_one]
  omega

/-- For fixed length, an interior count can be replaced by its bracketing
counts simultaneously for every contrast. -/
theorem lottery {u v x y z : Int} (p : 0≤u) (q : 0≤v)
    (eq : (u+v)*z=u*x+v*y) :
    (u+v)*(z*z) ≤ u*(x*x)+v*(y*y) := by
  have s := Int.mul_nonneg p (RampEnergy.sqn (x-z))
  have t := Int.mul_nonneg q (RampEnergy.sqn (y-z))
  have a := congrArg (fun i => i*z) eq
  dsimp only at a
  simp only [Int.mul_sub,Int.sub_mul,Int.add_mul,Int.mul_assoc,Int.mul_comm z x,Int.mul_comm z y] at s t a ⊢
  omega

#print axioms longSlope
#print axioms shortening
#print axioms lottery
end TripleSearch
