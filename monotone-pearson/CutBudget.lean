import OutputBudget
/-! Combinatorial and arithmetic bound on cuts made to enforce
a local budget on omitted cubic spline events. -/
namespace CutBudget

/-- Weights at one position are aggregated. When adding a position
exceeds the budget, that position starts a fresh piece, with no debt. -/
def cuts (cap : Nat) : List Nat → Nat → Nat
  | [],_ => 0
  | w::ws,d => if d+w≤cap then cuts cap ws (d+w) else 1+cuts cap ws 0

theorem charge (cap : Nat) (ws : List Nat) (d : Nat) :
    (cap+1)*cuts cap ws d ≤ d+ws.sum := by
  induction ws generalizing d with
  | nil => simp [cuts]
  | cons w ws ih =>
    rw [cuts,List.sum_cons]
    split
    · have := ih (d+w); omega
    · rw [Nat.mul_add,Nat.mul_one]
      have := ih 0; omega

theorem batches (cap : Nat) (bs : List (List Nat)) :
    (cap+1)*(bs.map (fun ws => cuts cap ws 0)).sum≤(bs.map List.sum).sum := by
  induction bs with
  | nil => simp
  | cons ws bs ih =>
    simp only [List.map_cons,List.sum_cons,Nat.mul_add]
    have := charge cap ws 0
    omega

/-- gamma=1/G. For bins of length at most 2W/B, a local mass
budget floor(W^3/(8 G h^3)) makes the total number of additional
cuts at most 64B when total mass times G is at most B^4. -/
theorem count (W B h G mass c : Nat) (wp : 0<W) (bp : 0<B)
    (bin : h*B ≤ 2*W) (gp : 0<G) (hp : 0<h)
    (balanced : mass*G≤B^4)
    (bill : (W^3/(8*G*h^3)+1)*c ≤ mass) : c≤64*B := by
  let D := 8*G*h^3
  have pos : 0<D := Nat.mul_pos (Nat.mul_pos (by decide) gp) (Nat.pow_pos hp)
  have quot : W^3≤(W^3/D+1)*D := by
    have rem := Nat.mod_lt (W^3) pos
    have eq := Nat.div_add_mod (W^3) D
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (W^3/D)]
    omega
  have power := Nat.pow_le_pow_left bin 3
  rw [Nat.mul_pow,Nat.mul_pow] at power
  have b3 := Nat.pow_pos (n:=3) bp
  have w3 := Nat.pow_pos (n:=3) wp
  have q : W^3*c≤mass*D := calc
    _ ≤ ((W^3/D+1)*D)*c := Nat.mul_le_mul_right _ quot
    _ = (W^3/D+1)*c*D := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right D bill
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos w3 b3)
  calc W^3*B^3*c = W^3*c*B^3 := by ac_rfl
       _ ≤ mass*D*B^3 := Nat.mul_le_mul_right _ q
       _ = 8*(mass*G)*(h^3*B^3) := by unfold D; ac_rfl
       _ ≤ 8*B^4*(2^3*W^3) := Nat.mul_le_mul (Nat.mul_le_mul_left 8 balanced) power
       _ = W^3*B^3*(64*B) := by
         rw [show B^4=B^3*B by exact Nat.pow_succ B 3]
         change 8*(B^3*B)*(8*W^3)=W^3*B^3*((8*8)*B)
         ac_rfl
#print axioms charge
#print axioms batches
#print axioms count
end CutBudget
