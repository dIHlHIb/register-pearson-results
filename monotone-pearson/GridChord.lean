import Std

/-! Bounds for integer linear interpolation under a uniform bound on
second differences. Endpoints and estimates can carry an integer scale. -/
namespace GridChord

private theorem convexMax (g : Nat → Int) (h i : Nat) (inside : i≤h)
    (first : g 0≤0) (last : g h≤0)
    (convex : ∀ j, j+2≤h → 0≤g (j+2)-2*g (j+1)+g j) : g i≤0 := by
  have rise (j : Nat) (top : j+1≤h) (pos : 0<g (j+1)) : g j<g (j+1) := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases low : g (j+1)≤0
      · omega
      have := ih (by omega) (by omega)
      have := convex j top
      rw [show j+1+1=j+2 by rfl]
      omega
  apply Int.le_of_not_gt
  intro bad
  have stays (j : Nat) (start : i≤j) (stop : j≤h) : 0<g j := by
    induction j with
    | zero => rwa [show 0=i by omega]
    | succ j ih =>
      by_cases eq : i=j+1
      · rwa [←eq]
      have p := ih (by omega) (by omega)
      cases j with
      | zero => omega
      | succ j =>
        have := rise j (by omega) p
        have := convex j stop
        rw [show j+1+1=j+2 by rfl]
        omega
  have := stays h inside (Nat.le_refl _)
  omega

private theorem curvature (H P J x y z u v : Int) :
    (2*(H*z-((H-(J+2))*u+(J+2)*v))-H*P*(J+2)*(H-(J+2))) -
    2*(2*(H*y-((H-(J+1))*u+(J+1)*v))-H*P*(J+1)*(H-(J+1))) +
    (2*(H*x-((H-J)*u+J*v))-H*P*J*(H-J)) = 2*H*(z-2*y+x+P) := by
  simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.one_mul,Int.mul_one]
  simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  simp only [←Int.mul_assoc]
  omega

private theorem upper (f : Nat → Int) (o h i L : Nat) (inside : i≤h)
    (curve : ∀ j, j+2≤h → (f (o+j+2)-2*f (o+j+1)+f (o+j)).natAbs≤L) :
    2*((h:Int)*f (o+i)-(((h-i:Nat):Int)*f o+(i:Int)*f (o+h))) ≤
      (h:Int)*L*i*(h-i : Nat) := by
  let g := fun j : Nat =>
    2*((h:Int)*f (o+j)-(((h:Int)-j)*f o+(j:Int)*f (o+h))) -
      (h:Int)*L*j*((h:Int)-j)
  have pos (j : Nat) (top : j+2≤h) : 0≤g (j+2)-2*g (j+1)+g j := by
    have c := curve j top
    unfold g
    simp only [←Nat.add_assoc,Int.natCast_add,Int.natCast_one,show ((2:Nat):Int)=2 by rfl]
    rw [curvature]
    exact Int.mul_nonneg (by omega) (by omega)
  have z : g 0≤0 := by simp [g]
  have e : g h≤0 := by simp [g]
  have val := convexMax g h i inside z e pos
  unfold g at val
  rw [Int.ofNat_sub inside]
  omega

theorem chord (f : Nat → Int) (o h i L : Nat) (inside : i≤h)
    (curve : ∀ j, j+2≤h → (f (o+j+2)-2*f (o+j+1)+f (o+j)).natAbs≤L) :
    2*((h:Int)*f (o+i)-(((h-i:Nat):Int)*f o+(i:Int)*f (o+h))).natAbs ≤ h*L*i*(h-i) := by
  have hi := upper f o h i L inside curve
  have lo := upper (fun j => -f j) o h i L inside (by
    intro j top
    have := curve j top
    dsimp only
    omega)
  simp only [Int.mul_neg] at lo
  apply Int.ofNat_le.mp
  simp only [Int.natCast_mul,show ((2:Nat):Int)=2 by rfl]
  omega

private theorem middle (h i : Nat) (hp : 0<h) (inside : i≤h) :
    3*i*(h-i)≤h*h-1 := by
  let j := h-i
  have size : h=i+j := by unfold j; omega
  have square : 2*(i*j)≤i*i+j*j := by
    by_cases le : i≤j
    · have cross := Nat.mul_le_mul_left (j-i) le
      simp only [Nat.sub_mul] at cross
      rw [Nat.mul_comm j i] at cross
      have sub := Nat.mul_le_mul_left i le
      have sub' := Nat.mul_le_mul_right j le
      omega
    · have cross := Nat.mul_le_mul_left (i-j) (show j≤i by omega)
      simp only [Nat.sub_mul] at cross
      rw [Nat.mul_comm j i] at cross
      have sub := Nat.mul_le_mul_right i (show j≤i by omega)
      rw [Nat.mul_comm j i] at sub
      have sub' := Nat.mul_le_mul_left j (show j≤i by omega)
      rw [Nat.mul_comm j i] at sub'
      omega
  have big : 4*(i*j)≤h*h := by
    rw [size,Nat.add_mul,Nat.mul_add,Nat.mul_add,Nat.mul_comm j i]
    omega
  have := Nat.mul_pos hp hp
  rw [Nat.mul_assoc]
  change 3*(i*j)≤_
  omega

private theorem blend (h l i S u v w a b : Int) :
    h*S*u-(l*a+i*b)=S*(h*u-(l*v+i*w))+(l*(S*v-a)+i*(S*w-b)) := by
  simp only [Int.mul_sub,Int.mul_add]
  simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  simp only [←Int.mul_assoc]
  omega

theorem approx (f : Nat → Int) (o h i L S E : Nat) (a b : Int)
    (hp : 0<h) (inside : i≤h)
    (curve : ∀ j, j+2≤h → (f (o+j+2)-2*f (o+j+1)+f (o+j)).natAbs≤L)
    (left : ((S:Int)*f o-a).natAbs≤E) (right : ((S:Int)*f (o+h)-b).natAbs≤E) :
    ((h:Int)*(S:Int)*f (o+i)-(((h-i:Nat):Int)*a+(i:Int)*b)).natAbs ≤
      h*E + S*h*L*(h*h-1)/6 := by
  let diff := (h:Int)*f (o+i)-(((h-i:Nat):Int)*f o+(i:Int)*f (o+h))
  have bound : S*diff.natAbs≤S*h*L*(h*h-1)/6 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0<6)).mpr
    calc
      _ = S*(3*(2*diff.natAbs)) := by change _*(2*3)=_; ac_rfl
      _ ≤ S*(3*(h*L*i*(h-i))) := Nat.mul_le_mul_left S
          (Nat.mul_le_mul_left 3 (chord f o h i L inside curve))
      _ = S*h*L*(3*i*(h-i)) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (middle h i hp inside)
  rw [blend _ _ _ _ _ (f o) (f (o+h)) a b,Nat.add_comm (h*E)]
  apply Nat.le_trans (Int.natAbs_add_le _ _)
  apply Nat.add_le_add
  · rw [Int.natAbs_mul]
    exact bound
  · apply Nat.le_trans (Int.natAbs_add_le _ _)
    rw [Int.natAbs_mul,Int.natAbs_mul]
    have t := Nat.add_le_add (Nat.mul_le_mul_left (h-i) left) (Nat.mul_le_mul_left i right)
    rwa [←Nat.add_mul,Nat.sub_add_cancel inside] at t

#print axioms chord
#print axioms approx
end GridChord
