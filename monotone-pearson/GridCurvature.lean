import BlockError

/-! The moving cross term of two bounded-increment residuals has
uniformly bounded second differences. Summation by parts moves one
difference from the signal to the template and leaves one endpoint. -/
namespace GridCurvature
open BlockError

def cross (W : Nat) (u v : Nat → Int) (k : Nat) :=
  total W (fun j => u (k+j)*v j)

theorem residual {x : Nat → Int} {N : Nat}
    (steps : ∀ i, i+1<N → 3≤x (i+1)-x i ∧ x (i+1)-x i≤5) :
    gentle N (fun i => x i-x 0-4*(i:Int)) := by
  intro i hi
  have := steps i hi
  simp only [Int.natCast_succ,Int.mul_add,Int.mul_one]
  omega

private theorem next (n k : Nat) (u v : Nat → Int) :
    cross (n+1) u v k=cross n u v k+u (k+n)*v n := rfl

theorem summationByParts {n k : Nat} {u v : Nat → Int}
    (a : gentle (k+(n+1)+2) u) (b : gentle (n+1) v) (origin : v 0=0) :
    (cross (n+1) u v (k+2)-2*cross (n+1) u v (k+1)+cross (n+1) u v k-
      (u (k+n+2)-u (k+n+1))*v n).natAbs≤n := by
  induction n with
  | zero => simp [cross,total,origin]
  | succ n ih =>
    have prev := ih (fun i hi => a i (by omega)) (fun i hi => b i (by omega))
    have cost : ((u (k+n+2)-u (k+n+1))*(v (n+1)-v n)).natAbs≤1 := by
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (a (k+n+1) (by omega)) (b n (by omega))
    have limit := Int.natAbs_sub_le
      (cross (n+1) u v (k+2)-2*cross (n+1) u v (k+1)+cross (n+1) u v k-
        (u (k+n+2)-u (k+n+1))*v n)
      ((u (k+n+2)-u (k+n+1))*(v (n+1)-v n))
    have step :
        cross (n+1+1) u v (k+2)-2*cross (n+1+1) u v (k+1)+cross (n+1+1) u v k-
          (u (k+(n+1)+2)-u (k+(n+1)+1))*v (n+1) =
        cross (n+1) u v (k+2)-2*cross (n+1) u v (k+1)+cross (n+1) u v k-
          (u (k+n+2)-u (k+n+1))*v n -
          (u (k+n+2)-u (k+n+1))*(v (n+1)-v n) := by
      rw [next (n+1),next (n+1),next (n+1),
          show k+2+(n+1)=k+n+3 by omega,show k+1+(n+1)=k+n+2 by omega,
          show k+(n+1)=k+n+1 by omega,show k+n+1+2=k+n+3 by omega,
          show k+n+1+1=k+n+2 by omega]
      simp only [Int.sub_mul,Int.mul_sub,Int.mul_add]
      omega
    rw [step]
    exact Nat.le_trans limit (Nat.add_le_add prev cost)

theorem size {W : Nat} {v : Nat → Int} (b : gentle W v) (origin : v 0=0)
    (i : Nat) (hi : i<W) : (v i).natAbs≤i := by
  induction i with
  | zero => simp [origin]
  | succ i ih =>
    have := ih (by omega)
    have := b i hi
    omega

theorem curvature {W k : Nat} {u v : Nat → Int} (wp : 0<W)
    (a : gentle (k+W+2) u) (b : gentle W v) (origin : v 0=0) :
    (cross W u v (k+2)-2*cross W u v (k+1)+cross W u v k).natAbs ≤ 2*(W-1) := by
  cases W with
  | zero => omega
  | succ n =>
    have inside := summationByParts (n:=n) (k:=k) a b origin
    have endpoint : ((u (k+n+2)-u (k+n+1))*v n).natAbs≤1*n := by
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (a (k+n+1) (by omega)) (size b origin n (by omega))
    omega

#print axioms residual
#print axioms summationByParts
#print axioms curvature
end GridCurvature
