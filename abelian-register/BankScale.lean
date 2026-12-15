import AxisBoundary
namespace RegisterLimit
theorem scaleChoice {v : Nat} (p : 0<v) :
    ∃ u : Nat, 0<u ∧ v≤6*(u*u) ∧ 6*((u-1)*(u-1))<v := by
  have w := Nat.mul_le_mul_left v (show 1≤v by omega)
  rw [Nat.mul_one] at w
  obtain ⟨u,h,l⟩ := RegisterLower.least (fun i => v≤6*(i*i)) v (by omega)
  have z : 0<u := by
    by_cases j : u=0
    · rw [j] at h;omega
    omega
  refine ⟨u,z,h,?_⟩
  by_cases k : v≤6*((u-1)*(u-1))
  · have := l _ k; omega
  omega

theorem bankCap {u v r w : Nat} (p : 0<u) (h : v≤6*(u*u))
    (hr : r*r≤1600*v) (hg : u≤8*(w-v)) : (r+1)*(r+1)≤1600*w := by
  have a : r≤98*u := by
    by_cases e : 98*u<r
    · have t := Nat.mul_le_mul (Nat.le_of_lt e) (Nat.le_of_lt e)
      have c := Nat.mul_pos p p
      rw [Nat.mul_assoc,←Nat.mul_assoc u,Nat.mul_comm u 98,Nat.mul_assoc] at t
      omega
    omega
  rw [Nat.mul_add,Nat.mul_one,Nat.add_mul,Nat.one_mul];omega

theorem bankEdge {u v : Nat} (p : 0<u) (h : 6*((u-1)*(u-1))<v) :
    40*u*((u-1)/8)<v := by
  let d := (u-1)/8
  have a : 8*d≤u-1 := Nat.mul_div_le _ _
  by_cases e : d=0
  · change 40*u*d<v
    rw [e,Nat.mul_zero];omega
  have f := Nat.mul_le_mul_left d (show u≤(u-1)+1 by omega)
  have c := Nat.mul_le_mul_left (u-1) a
  have t := Nat.mul_le_mul_left d (show 5≤u-1 by omega)
  rw [←Nat.mul_assoc,Nat.mul_comm (u-1) 8,Nat.mul_assoc] at c
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm d (u-1),Nat.mul_comm d u] at f
  rw [Nat.mul_comm d 5,Nat.mul_comm d (u-1)] at t
  change 40*u*d<v
  rw [Nat.mul_assoc];omega
#print axioms bankCap
#print axioms bankEdge
end RegisterLimit
