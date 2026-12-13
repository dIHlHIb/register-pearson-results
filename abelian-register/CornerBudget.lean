import Corner

/-! Arithmetic sufficient conditions for an exact low-deficit interval. -/
namespace Slope.Corner
variable {N : Nat}

def loss (p : Corner N) := p.a*p.jump-p.b

def band (p : Corner N) (K t k : Nat) :=
  2*t + 2*(K*p.loss*k)+k ≤ p.c*t ∧
  K*p.loss*k+p.jump*k+(p.r+1)*((p.c-1)*k) ≤ t+p.r

/-- A deliberately uniform denominator; optimized dual inequalities can
    certify much wider bands for individual alphabets. -/
def denominator (p : Corner N) (K : Nat) :=
  2*(K*p.loss)+1+p.jump+(p.r+1)*(p.c-1)

theorem largeBand (p : Corner N) {K t k : Nat} (levels : 3≤p.c)
    (big : p.denominator K*k ≤ t) : p.band K t k := by
  have h := Nat.mul_le_mul_right t levels
  simp only [denominator,Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at big
  unfold band
  simp only [Nat.mul_assoc,Nat.add_mul,Nat.one_mul]
  omega

private theorem scaled (p : Corner N) {K t k D M : Nat}
    (cost : 2*D ≤ p.r*t+p.jump*k) (cap : M+k ≤ p.c*t+1) :
    K*p.a*(2*D) + K*p.b*M ≤ K*p.P*t + K*p.b + K*p.loss*k := by
  have z := Nat.mul_le_mul_left (K*p.a) cost
  have v := Nat.mul_le_mul_left (K*p.b) cap
  have lin : K*p.loss*k + K*p.b*k = K*p.a*(p.jump*k) := by
    rw [←Nat.add_mul,←Nat.mul_add,loss,Nat.sub_add_cancel p.cheap]
    simp [Nat.mul_assoc]
  rw [Nat.mul_add] at z
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_one] at v
  unfold P
  rw [Nat.mul_add K (p.a*p.r),Nat.add_mul]
  rw [←Nat.mul_assoc K p.a p.r,←Nat.mul_assoc K p.b p.c,
    Nat.mul_assoc (K*p.a) p.r, Nat.mul_assoc (K*p.b) p.c]
  omega

theorem tests (p : Corner N) {K t k D M : Nat} (kp : 0<K*p.b)
    (cost : 2*D ≤ p.r*t+p.jump*k) (cap : M+k ≤ p.c*t+1) (zone : p.band K t k) :
    2*(K*p.a*(2*D)+(K*p.b-1)*M) + 1*M < 2*((K*p.P-1)*t+(K*p.b-1)+1) ∧
    (K*p.a+1)*(2*D)+K*p.b*M+(p.r+1)*((p.c-1)*k) ≤
      (K*p.P+p.r+1)*t+K*p.b+(p.r+1)-1 := by
  let m := p.c*t+1-k
  have h : m+k = p.c*t+1 := by unfold m; omega
  have large : M≤m := by omega
  have z := scaled (K:=K) p cost (Nat.le_of_eq h)
  have w := scaled (K:=K) p cost cap
  have inc := Nat.mul_le_mul_left (K*p.b-1) large
  have lin : (K*p.b-1)*m+m = K*p.b*m := by
    rw [←Nat.succ_mul, show (K*p.b-1).succ=K*p.b by omega]
  have high := Nat.mul_le_mul_right t (show K*p.P ≤ K*p.P-1+1 by omega)
  rw [Nat.add_mul,Nat.one_mul] at high
  obtain ⟨b,d⟩ := zone
  rw [Nat.one_mul,Nat.add_mul (K*p.a),Nat.one_mul,Nat.add_mul (K*p.P+p.r),
    Nat.add_mul (K*p.P),Nat.one_mul]
  constructor <;> omega

#print axioms largeBand
#print axioms tests
end Slope.Corner
