import DyadicBudget

/-! Finite counts for the retry schedule. Entries of the noise list
    are samples with multiplicity, one per equally likely seed. -/
namespace DyadicRetry

def failures (W G h j δ : Nat) (noise : List Nat) :=
  (noise.filter (fun z => decide (W^3<64*G*h^3*2^j*(z+δ)))).length

theorem inheritance {W G h j δ : Nat}
    (prior : 64*G*(2*h)^3*δ*2^j≤W^3) :
    4*64*G*h^3*2^(j+1)*δ≤W^3 := by
  apply Nat.le_trans _ prior
  rw [Nat.mul_pow,Nat.pow_succ 2 j]
  exact Nat.le_of_eq (by change _=64*G*((4*2)*h^3)*δ*2^j; ac_rfl)

theorem payoff {W G h j δ : Nat} (noise : List Nat)
    (prior : 4*64*G*h^3*2^j*δ≤W^3) :
    W^3*(3*failures W G h j δ noise)≤4*64*G*h^3*2^j*noise.sum := by
  let a := 64*G*h^3*2^j
  have eq : 4*64*G*h^3*2^j=4*a := by unfold a; ac_rfl
  rw [eq] at prior ⊢
  unfold failures
  induction noise with
  | nil => simp
  | cons z zs ih =>
    rw [List.filter_cons,List.sum_cons,Nat.mul_add (4*a)]
    split
    · rename_i fail
      have high : W^3<a*(z+δ) := of_decide_eq_true fail
      rw [Nat.mul_add] at high
      rw [List.length_cons,Nat.mul_succ,Nat.mul_add (W^3),Nat.mul_comm (W^3) 3]
      rw [Nat.mul_assoc 4 a] at prior ⊢
      omega
    · omega

theorem average {W R G B M h j : Nat} {noise : List Nat}
    (bp : 0<B) (slots : 16384*B≤M) (target : 16*R^2*G≤B^4)
    (width : h*2^j*B≤2*W) (budget : noise.sum*M≤128*R^2*noise.length) :
    4*64*G*h^3*2^j*noise.sum≤W^3*noise.length := by
  have time : (2^j)≤(2^j)^3 := Nat.le_pow (by decide)
  have power := Nat.pow_le_pow_left width 3
  rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_pow] at power
  have small := Nat.le_trans (Nat.mul_le_mul_right (B^3) (Nat.mul_le_mul_left (h^3) time)) power
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (show 0<M by omega) (Nat.pow_pos (n:=3) bp))
  calc
    _ = 4*64*G*(h^3*2^j*B^3)*(noise.sum*M) := by ac_rfl
    _ ≤ 4*64*G*(2^3*W^3)*(128*R^2*noise.length) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ small) budget
    _ = (W^3*noise.length)*(16384*(16*R^2*G)) := by
      rw [show (16384:Nat)=4*64*2^3*8 by decide,show (128:Nat)=8*16 by decide]
      ac_rfl
    _ ≤ (W^3*noise.length)*(16384*B^4) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ target)
    _ = (W^3*noise.length)*(16384*B*B^3) := by rw [Nat.pow_succ B 3]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ slots)

theorem third {W R G B M h j δ : Nat} {noise : List Nat}
    (wp : 0<W) (bp : 0<B) (slots : 16384*B≤M) (target : 16*R^2*G≤B^4)
    (width : h*2^j*B≤2*W) (prior : 4*64*G*h^3*2^j*δ≤W^3)
    (budget : noise.sum*M≤128*R^2*noise.length) :
    3*failures W G h j δ noise≤noise.length :=
  Nat.le_of_mul_le_mul_left
    (Nat.le_trans (payoff noise prior) (average bp slots target width budget))
    (Nat.pow_pos wp)

theorem half {W R G B M h j δ : Nat} {noise : List Nat}
    (wp : 0<W) (bp : 0<B) (slots : 16384*B≤M) (target : 16*R^2*G≤B^4)
    (width : h*2^j*B≤2*W) (prior : 4*64*G*h^3*2^j*δ≤W^3)
    (budget : noise.sum*M≤128*R^2*noise.length) :
    2*failures W G h j δ noise≤noise.length := by
  have := third wp bp slots target width prior budget
  omega

theorem union {count k : Nat} (size : count≤2^k) : 8*count≤2^(k+3) := by
  rw [Nat.pow_add,Nat.mul_comm 8]
  exact Nat.mul_le_mul_right 8 size

/-- Among (k+3)-tuples of seeds, an elementary union count for at most
    2^k cells gives at most one eighth of the sample space. -/
theorem repeated {count k bad all : Nat} (size : count≤2^k) (few : 2*bad≤all) :
    8*count*bad^(k+3)≤all^(k+3) := by
  apply Nat.le_trans (Nat.mul_le_mul_right _ (union size))
  rw [←Nat.mul_pow]
  exact Nat.pow_le_pow_left few _

theorem selector {r s R G B U T : Nat}
    (size : r+s≤R) (gap : G≤U^6) (balanced : 16*R^2*G≤B^4)
    (minimal : (B-1)^4<16*R^2*G) (budget : T≤147*B) :
    (if (r*s)^4<16*R^2*G then r*s else B+8*T)≤2354*R*U := by
  have prod : r*s≤R^2 := by
    rw [Nat.pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  have small := DyadicBudget.sixth gap minimal
  rw [Nat.mul_assoc 2] at small
  rw [Nat.mul_assoc 2354]
  split
  · rename_i low
    have le : r*s≤B := by
      apply Nat.le_of_not_gt
      intro big
      have := Nat.pow_le_pow_left (Nat.le_of_lt big) 4
      omega
    omega
  · rename_i high
    have le : B≤r*s := by
      apply Nat.le_of_not_gt
      intro big
      have := Nat.pow_le_pow_left (show r*s≤B-1 by omega) 4
      omega
    omega

#print axioms inheritance
#print axioms payoff
#print axioms average
#print axioms third
#print axioms half
#print axioms union
#print axioms repeated
#print axioms selector
end DyadicRetry
