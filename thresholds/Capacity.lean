import Tradeoff
namespace GridCost
variable {w i d : Nat} [NeZero w]

/-- d is the largest integer with d(d+1)<w. The maximum even
    length of a strict-majority promise is 2*(w-1+d). -/
theorem capacity (l : d*(d+1)<w) (h : w≤(d+1)*(d+2)) :
    Feasible w i i ↔ i+2≤w+d := by
  rw [sortedExact (Nat.le_refl _)]
  let a := i+2-w
  rw [show (i+2-w)*(i+2-w)+(i+2-w) = a*(a+1) by simp [a,Nat.mul_add]]
  constructor
  · intro p
    by_cases k : a≤d
    · unfold a at k;omega
    have := Nat.mul_le_mul (by omega : d+1≤a) (by omega : d+2≤a+1)
    omega
  intro p
  have z : a≤d := by unfold a;omega
  have := Nat.mul_le_mul z (by omega : a+1≤d+1)
  omega

theorem tenBits : Feasible 1024 1053 1053 ∧ ¬Feasible 1024 1054 1054 := by
  have z (j : Nat) := capacity (i:=j) (w:=1024) (d:=31) (by decide) (by decide)
  rw [z,z];decide

#print axioms capacity
#print axioms tenBits
end GridCost
