import Corner

namespace Slope.Corner

private theorem scaled {N : Nat} (p : Corner N) (K j : Nat) (hj : j≤N) :
    K*p.P ≤ (K*p.a)*j+(K*p.b)*(N/(j+1)) := by
  have h := Nat.mul_le_mul_left K (p.support j hj)
  change K*p.P≤K*(p.a*j+p.b*(N/(j+1))) at h
  rwa [Nat.mul_add,←Nat.mul_assoc,←Nat.mul_assoc] at h

theorem denseCert {N : Nat} (p : Corner N) (K : Nat) (big : 2*N+2≤K*p.b) :
    Dual.Charge N (K*p.a) (K*p.b-1) (K*p.P-1) (fun j => 1*j) := by
  intro row
  let j := row.val
  let q := N/(j+1)
  have fit : j≤N := Nat.le_of_lt_succ row.isLt
  have floor : q≤N := Nat.div_le_self _ _
  have base := scaled p K j fit
  change K*p.P≤K*p.a*j+K*p.b*q at base
  have cost : (K*p.b-1)*q+q=K*p.b*q := by
    rw [←Nat.succ_mul,show (K*p.b-1).succ=K*p.b by omega]
  change 2*(K*p.P-1)≤2*(K*p.a*j+(K*p.b-1)*q)+(K*p.b-1) ∧
    (2*j+2≤N → K*p.P-1≤K*p.a*j+(K*p.b-1)*q+1*q) ∧
    (N<2*j+2 → K*p.P-1≤K*p.a*j+(K*p.b-1)*q)
  refine ⟨by omega,fun _ => by omega,?_⟩
  intro large
  have few : q<2 := (Nat.div_lt_iff_lt_mul (by omega : 0<j+1)).mpr (by omega)
  omega

theorem stepsCert {N : Nat} (p : Corner N) (levels : 3≤p.c) (K : Nat)
    (big : 2*N+2≤K*p.b) :
    Dual.Charge N (K*p.a+1) (K*p.b) (K*p.P+p.r+1) (Dual.steps p.c (p.r+1)) := by
  intro row
  let j := row.val
  let q := N/(j+1)
  have fit : j≤N := Nat.le_of_lt_succ row.isLt
  have base := scaled p K j fit
  change K*p.P≤K*p.a*j+K*p.b*q at base
  have corner : (p.r+1)*p.c≤N := by have := p.factor; have := p.positive; omega
  have triple := Nat.mul_le_mul_left (p.r+1) levels
  have low (le : j≤p.r) : p.c≤q := by
    apply (Nat.le_div_iff_mul_le (by omega : 0<j+1)).mpr
    rw [Nat.mul_comm]
    exact Nat.le_trans (Nat.mul_le_mul_right p.c (by omega : j+1≤p.r+1)) corner
  change 2*(K*p.P+p.r+1)≤2*((K*p.a+1)*j+K*p.b*q)+K*p.b ∧
    (2*j+2≤N → K*p.P+p.r+1≤(K*p.a+1)*j+K*p.b*q+Dual.steps p.c (p.r+1) q) ∧
    (N<2*j+2 → K*p.P+p.r+1≤(K*p.a+1)*j+K*p.b*q)
  simp only [Nat.add_mul (K*p.a) 1 j,Nat.one_mul]
  refine ⟨by omega,?_,fun _ => by omega⟩
  intro _
  by_cases le : j≤p.r
  · rw [Dual.steps,if_pos (low le)]
    omega
  · omega

#print axioms denseCert
#print axioms stepsCert
end Slope.Corner
