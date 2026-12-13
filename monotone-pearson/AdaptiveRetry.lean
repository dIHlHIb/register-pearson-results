import DyadicSkew
import AdaptiveCost

namespace Adaptive
open DyadicMean DyadicOdds BucketTail BucketBudget

def missed (Z c δ : Nat) (noise : List Nat) :=
  (noise.filter (fun u => decide (Z<c*(u+δ)))).length

theorem loss {Z c δ : Nat} (l : List Nat) (prior : 4*c*δ≤Z) :
    Z*(3*missed Z c δ l)≤4*c*l.sum := by
  unfold missed
  induction l with
  | nil => simp
  | cons u l ih =>
    rw [List.filter_cons,List.sum_cons,Nat.mul_add (4*c)]
    split
    · rename_i fail
      have h := of_decide_eq_true fail
      rw [Nat.mul_add] at h
      rw [List.length_cons,Nat.mul_succ,Nat.mul_add Z]
      rw [Nat.mul_assoc 4 c] at prior ⊢
      omega
    omega

theorem fraction {W B A h j M δ : Nat} {l : List Nat}
    (wp : 0<W) (bp : 0<B) (ap : 0<A) (width : h*2^j*B≤2*W)
    (slots : 16384*B≤M) (prior : 4*(16*B^4*h^3*2^j)*δ≤A*W^3)
    (mean : l.sum*M≤32*A*l.length) :
    3*missed (A*W^3) (16*B^4*h^3*2^j) δ l≤l.length := by
  have cube := Nat.pow_le_pow_left width 3
  rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_pow] at cube
  have bound := Nat.le_trans (Nat.mul_le_mul_right (B^3) (Nat.mul_le_mul_left (h^3)
    (Nat.le_pow (by decide : 0<3) (a:=2^j)))) cube
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos ap (Nat.pow_pos (n:=3) wp))
  apply Nat.le_trans (loss l prior)
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0<M)
  calc
    _ = 64*B*(h^3*2^j*B^3)*(l.sum*M) := by
      rw [Nat.pow_succ B 3]
      change _=(4*16)*B*(h^3*2^j*B^3)*(l.sum*M)
      ac_rfl
    _ ≤ 64*B*(2^3*W^3)*(32*A*l.length) := Nat.mul_le_mul (Nat.mul_le_mul_left _ bound) mean
    _ = A*W^3*l.length*(16384*B) := by
      change 64*B*(8*W^3)*(32*A*l.length)=A*W^3*l.length*((64*8*32)*B)
      ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ slots

theorem third {D M W B h j k δ A : Nat} (xs ys : List Event)
    (dp : ∃ d : Nat, D=2^d) (mp : ∃ m : Nat, M=2^m)
    (wp : 0<W) (bp : 0<B) (ap : 0<A) (slots : 16384*B≤M)
    (width : (2*h)*2^j*B≤2*W) (prior : 4*(16*B^4*(2*h)^3*2^j)*δ≤A*W^3)
    (size : ∀ x∈xs, ∀ y∈ys, x.1/(2*h)+y.1/(2*h)<M*D)
    (aim : k/(2*h)<M*D) (mass : sumAbs xs*sumAbs ys=A) :
    3*missed (A*W^3) (16*B^4*(2*h)^3*2^j) δ
      ((odds (M*D)).map (noise h k D M xs ys)) ≤ (odds (M*D)).length := by
  have z := DyadicSkew.absoluteMean _ xs ys (DyadicCoin.collisions dp mp (by omega)) size aim
  rw [mass] at z
  have r := fraction (l:=(odds (M*D)).map (noise h k D M xs ys))
    wp bp ap width slots prior (by rwa [List.length_map])
  rwa [List.length_map] at r

#print axioms loss
#print axioms fraction
#print axioms third
end Adaptive
