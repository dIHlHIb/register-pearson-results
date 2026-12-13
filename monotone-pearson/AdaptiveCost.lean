import Adaptive
import DyadicRetry

/-! Cross-multiplied budgets for a scale-free round.
    A is the product of the two absolute interior masses, B is the
    number of target cells, and E is in six times dot-product units. -/
namespace Adaptive
open DyadicBudget DyadicPath DyadicAlgorithm
open BucketTail (Event)

theorem path {W A B : Nat} (h e : Nat → Nat) (n : Nat)
    (checked : ∀ j, j<n → 64*B^4*h j^3*e j*2^j≤4*A*W^3) :
    8*B^4*((List.range n).map (fun j => h j^3*e j)).sum≤A*W^3 := by
  let v := fun j => h j^3*e j
  have estimate := geometric 2 (4*A*W^3) n (fun j => 64*B^4*v j) (by
    intro j hj
    unfold v
    apply Nat.le_trans _ (checked j hj)
    exact Nat.le_of_eq (by change 2^j*(64*B^4*(h j^3*e j))=_; ac_rfl))
  have factor (l : List Nat) :
      (l.map (fun j => 64*B^4*v j)).sum=8*(8*B^4*(l.map v).sum) := by
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons,List.sum_cons,ih,Nat.mul_add]
      rw [show 64*B^4*v i=8*(8*B^4*v i) by change (8*8)*B^4*v i=_; ac_rfl]
  rw [factor,show 4*A*W^3=4*(A*W^3) by ac_rfl] at estimate
  change 8*B^4*((List.range n).map v).sum≤A*W^3
  omega

theorem radius {k W A B d : Nat} {xs ys : List Event} {b : Plan}
    (checked : ∀ j, j<d → 64*B^4*b.width j^3*
      (runProduct k xs ys b (j+1)).slack*2^j≤4*A*W^3)
    (leaf : 16*B^4*(runProduct k xs ys b d).high*b.width d*
      (b.width d-1)*(b.width d-2)≤6*(4*A*W^3)) :
    8*B^4*budgetProduct k xs ys b d≤13*(A*W^3) := by
  have h : 8*B^4*spentProduct k xs ys b d≤A*W^3 :=
    path b.width (fun j => (runProduct k xs ys b (j+1)).slack) d checked
  unfold budgetProduct DyadicTerminal.radius
  generalize (runProduct k xs ys b d).high=U at leaf ⊢
  rw [Nat.mul_add]
  rw [show 16*B^4*U*b.width d*(b.width d-1)*(b.width d-2)=
      2*(8*B^4*(U*b.width d*(b.width d-1)*(b.width d-2))) by
        change (2*8)*B^4*U*b.width d*(b.width d-1)*(b.width d-2)=_; ac_rfl,
      show 4*A*W^3=4*(A*W^3) by ac_rfl] at leaf
  omega

theorem splitCost {W A B h U m e : Nat}
    (estimate : U≤m+8*e) (inherited : 64*B^4*h^3*e≤4*A*W^3)
    (heavy : 6*(4*A*W^3)<16*B^4*U*h*(h-1)*(h-2)) :
    A*W^3<B^4*h^3*m := by
  have cmp : 16*B^4*U*h*(h-1)*(h-2)≤16*B^4*h^3*U := by
    rw [Nat.pow_succ h 2,Nat.pow_two,show 16*B^4*(h*h*h)*U=16*B^4*U*h*h*h by ac_rfl]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
  have z := Nat.mul_le_mul_left (16*B^4*h^3) estimate
  rw [Nat.mul_add,show 16*B^4*h^3*m=16*(B^4*h^3*m) by ac_rfl,
    show 16*B^4*h^3*(8*e)=2*(64*B^4*h^3*e) by
      change (2*8)*B^4*h^3*(8*e)=2*((8*8)*B^4*h^3*e); ac_rfl] at z
  rw [show 4*A*W^3=4*(A*W^3) by ac_rfl] at inherited heavy
  omega

theorem perLevel {W A B h j T : Nat} (ap : 0<A) (wp : 0<W)
    (width : h*2^j*B≤2*W) (charge : A*W^3*T≤B^4*h^3*(2*A)) :
    8^j*T≤16*B := by
  have cube := Nat.pow_le_pow_left width 3
  rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul,Nat.mul_comm j 3,Nat.pow_mul,Nat.mul_pow] at cube
  have cap := Nat.mul_le_mul_right (8^j) charge
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos ap (Nat.pow_pos (n:=3) wp))
  calc
    _ = A*W^3*T*8^j := by ac_rfl
    _ ≤ _ := cap
    _ = (h^3*8^j*B^3)*(B*(2*A)) := by rw [Nat.pow_succ B 3]; ac_rfl
    _ ≤ (2^3*W^3)*(B*(2*A)) := Nat.mul_le_mul_right _ cube
    _ = _ := by change 8*W^3*(B*(2*A))=A*W^3*((8*2)*B); ac_rfl

#print axioms path
#print axioms radius
#print axioms splitCost
#print axioms perLevel
end Adaptive
