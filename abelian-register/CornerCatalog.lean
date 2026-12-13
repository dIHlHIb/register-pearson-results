import CornerExact

/-! A solver can propose the numbers. The checker uses only finite
    inequalities, and the resulting implication is universal in t,k,D. -/
namespace Slope
structure Entry where
  c : Nat
  r : Nat
  jump : Nat
  a : Nat
  b : Nat
  A : Nat
  C : Nat
  P : Nat
  J : Nat
  U : Nat
  V : Nat
  K : Nat
  H : Nat

namespace Entry
variable {N t k D M : Nat}

def Valid (e : Entry) (N : Nat) :=
  2≤e.c ∧ (e.r+1)*e.c+e.jump=N+1 ∧ 0<e.jump ∧ e.jump≤e.r+1 ∧ 0<e.a ∧
  0<e.b ∧ e.b≤e.a*e.jump ∧ 0<e.H ∧
  (∀ j : Fin (N+1), e.a*e.r+e.b*e.c ≤ e.a*j.val+e.b*(N/(j.val+1))) ∧
  Dual.Charge N e.A e.C e.P (fun j => e.J*j) ∧
  Dual.Charge N e.U e.V e.K (Dual.steps e.c e.H)

def corner (e : Entry) (h : e.Valid N) : Corner N where
  c := e.c
  r := e.r
  jump := e.jump
  a := e.a
  b := e.b
  levels := h.1
  factor := h.2.1
  positive := h.2.2.1
  fits := h.2.2.2.1
  apos := h.2.2.2.2.1
  bpos := h.2.2.2.2.2.1
  cheap := h.2.2.2.2.2.2.1
  support := fun j hj => h.2.2.2.2.2.2.2.2.1 ⟨j,Nat.lt_succ_of_le hj⟩

def limit (e : Entry) (t k : Nat) := 2*((e.r*t+e.jump*k-1)/2)

def Eligible (e : Entry) (t k : Nat) :=
  let m := e.c*t+1-k
  let R := e.limit t k
  k≤t ∧ (k=0 ∨
    (2*(e.A*R+e.C*m)+e.J*m < 2*(e.P*t+e.C+e.J) ∧
     e.U*R+e.V*m+e.H*max 2 ((e.c-1)*k) ≤ e.K*t+e.V+e.H-1))

theorem necessary {e : Entry} (h : e.Valid N) (p : e.Eligible t k)
    (m : M ≤ e.c*t+1-k) (ok : Register.Feasible t N D M) :
    e.r*t+e.jump*k ≤ 2*D := by
  let pt := e.corner h
  have c : M≤pt.c*t+1-k := m
  change pt.r*t+pt.jump*k ≤ 2*D
  rcases p.2 with zero|⟨dense,many⟩
  · subst k; simpa using pt.atZero c ok
  apply Nat.le_of_not_gt
  intro less
  have lim : 2*D ≤ e.limit t k := by
    change 2*D < e.r*t+e.jump*k at less
    unfold limit
    omega
  have u := Nat.mul_le_mul_left e.A lim
  have v := Nat.mul_le_mul_left e.U lim
  have z := Nat.mul_le_mul_left e.C m
  have w := Nat.mul_le_mul_left e.V m
  have y := Nat.mul_le_mul_left e.J m
  have nz := Register.nonempty ok
  obtain ⟨G,g,size,l,len,safe,good,r⟩ := witness ok
  obtain ⟨_,_,_,_,_,_,_,pos,_,de,st⟩ := h
  have b : 2*(e.A*(2*D)+e.C*M)+e.J*M < 2*(e.P*l.length+e.C+e.J) := by
    rw [len]; omega
  have s : e.U*(2*D)+e.V*M+e.H*max 2 ((e.c-1)*k)≤e.K*l.length+e.V+e.H-1 := by
    rw [len]; omega
  obtain ⟨d,a,lift,lt,room⟩ := Dual.lift safe r size de st pos (Nat.le_max_left _ _) b s
  have f : a+k≤pt.c*l.length := by rw [len]; omega
  have count : (pt.c-1)*k≤Dual.useful pt.c d l := Nat.le_trans (Nat.le_max_right _ _) room
  have x := pt.lower lift f good count
  rw [len] at x
  omega

theorem exact {e : Entry} (h : e.Valid N) (p : e.Eligible t k) :
    Register.Feasible t N D (e.c*t+1-k) ↔ e.r*t+e.jump*k≤2*D :=
  ⟨necessary h p (Nat.le_refl _),fun err => (e.corner h).upper p.1 (Nat.le_refl _) err⟩

#print axioms necessary
#print axioms exact
end Entry
end Slope
