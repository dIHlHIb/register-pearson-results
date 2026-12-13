import Std

/-! Deterministic work and error bounds conditional on verified
    mass certificates. No independence of levels or cells is needed. -/
namespace DyadicBudget

/-- The inequality permits an overestimate at each of eight lookups. -/
theorem heavy {W G h D j M m : Nat} (estimate : M≤m+8*D)
    (verified : 64*G*h^3*D*2^j≤W^3) (split : 6*W^3<16*G*h^3*M) :
    W^3<8*G*h^3*m := by
  have tiny := Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0<2))) verified
  have bound := Nat.mul_le_mul_left (16*G*h^3) estimate
  rw [Nat.mul_add,show 16*G*h^3*(8*D)=2*(64*G*h^3*D) by
    change (2*8)*G*h^3*(8*D)=2*((8*8)*G*h^3*D); ac_rfl,
    show 16*G*h^3*m=2*(8*G*h^3*m) by change (2*8)*G*h^3*m=_; ac_rfl] at bound
  omega

/-- A finite geometric bound requiring no rational arithmetic. -/
theorem geometric (d A n : Nat) (a : Nat → Nat)
    (bill : ∀ j, j<n → d^j*a j≤A) :
    d*((List.range n).map a).sum ≤ d*A+((List.range n).map a).sum := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    let t := fun j => a (j+1)
    have head := bill 0 (by omega)
    rw [Nat.pow_zero,Nat.one_mul] at head
    have tail := ih (fun j => d*t j) (by
      intro j hj
      rw [←Nat.mul_assoc,←Nat.pow_succ]
      exact bill (j+1) (by omega))
    have factor (l : List Nat) : (l.map (fun j => d*t j)).sum=d*(l.map t).sum := by
      induction l with
      | nil => simp
      | cons j l h => simp only [List.map_cons,List.sum_cons,Nat.mul_add,h]
    rw [factor] at tail
    have paid := Nat.mul_le_mul_left d head
    rw [List.range_succ_eq_map,List.map_cons,List.sum_cons,List.map_map]
    change d*(a 0+((List.range n).map t).sum)≤d*A+(a 0+((List.range n).map t).sum)
    by_cases dz : d=0
    · simp [dz]
    have small : d*((List.range n).map t).sum≤ A+((List.range n).map t).sum :=
      Nat.le_of_mul_le_mul_left (by rw [Nat.mul_add]; exact tail) (by omega : 0<d)
    rw [Nat.mul_add]
    have diff := Nat.le_mul_of_pos_right (A-a 0) (by omega : 0<d)
    rw [Nat.sub_mul,Nat.mul_comm A d,Nat.mul_comm (a 0) d] at diff
    omega

theorem path {W G : Nat} (h D : Nat → Nat) (n : Nat)
    (verified : ∀ j, j<n → 64*G*h j^3*D j*2^j≤W^3) :
    32*G*((List.range n).map (fun j => h j^3*D j)).sum≤W^3 := by
  let v := fun j => h j^3*D j
  have bill := geometric 2 (W^3) n (fun j => 64*G*v j) (by
    intro j hj
    unfold v
    exact Nat.le_trans (Nat.le_of_eq (by
      show 2^j*(64*G*(h j^3*D j))=64*G*h j^3*D j*2^j
      ac_rfl)) (verified j hj))
  have factor (l : List Nat) :
      (l.map (fun j => 64*G*v j)).sum=2*(32*G*(l.map v).sum) := by
    induction l with
    | nil => simp
    | cons j l ih =>
      rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,ih,
        Nat.mul_add (32*G),Nat.mul_add 2]
      rw [show 64*G*v j=2*(32*G*v j) by change (2*32)*G*v j=_; ac_rfl]
  rw [factor] at bill
  change 32*G*((List.range n).map v).sum≤W^3
  omega

structure Cell where
  actual : Nat
  upper : Nat
  excess : Nat

def Cell.Valid (W G h j : Nat) (c : Cell) : Prop :=
  c.upper ≤ c.actual + 8*c.excess ∧ 64*G*h^3*c.excess*2^j ≤ W^3

def splits (W G h : Nat) (cells : List Cell) :=
  (cells.filter (fun c => decide (6*W^3<16*G*h^3*c.upper))).length

theorem charge (W G h j : Nat) (cells : List Cell)
    (valid : ∀ c∈cells, c.Valid W G h j) :
    W^3*splits W G h cells ≤ 8*G*h^3*(cells.map Cell.actual).sum := by
  unfold splits
  induction cells with
  | nil => simp
  | cons c cells ih =>
    have prev := ih (fun d hd => valid d (by simp [hd]))
    rw [List.map_cons,List.sum_cons,Nat.mul_add,List.filter_cons]
    split
    · rename_i go
      have ok := valid c (by simp)
      have bill := heavy ok.1 ok.2 (of_decide_eq_true go)
      rw [List.length_cons,Nat.mul_succ]
      omega
    · omega

theorem layer {W R G B H j : Nat} {cells : List Cell}
    (wp : 0<W) (bp : 0<B) (target : 16*R^2*G≤B^4)
    (root : B*H≤2*W)
    (valid : ∀ c∈cells, c.Valid W G (H/2^j) j)
    (mass : (cells.map Cell.actual).sum≤32*R^2) :
    8^j*splits W G (H/2^j) cells ≤ 128*B := by
  let h := H/2^j
  have width : B*(2^j*h)≤2*W :=
    Nat.le_trans (Nat.mul_le_mul_left B (Nat.mul_div_le _ _)) root
  have rate := Nat.pow_le_pow_left width 3
  rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul,Nat.mul_comm j 3,Nat.pow_mul,Nat.mul_pow] at rate
  have raw := Nat.le_trans (charge W G h j cells valid) (Nat.mul_le_mul_left _ mass)
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.pow_pos (n:=3) wp) (Nat.pow_pos (n:=3) bp))
  calc
    _ = W^3*splits W G h cells*(B^3*8^j) := by unfold h; ac_rfl
    _ ≤ 8*G*h^3*(32*R^2)*(B^3*8^j) := Nat.mul_le_mul_right _ raw
    _ = 16*(16*R^2*G)*(B^3*(8^j*h^3)) := by
      change 8*G*h^3*((2*16)*R^2)*(B^3*8^j)=(8*2)*(16*R^2*G)*(B^3*(8^j*h^3))
      ac_rfl
    _ ≤ 16*B^4*(2^3*W^3) := Nat.mul_le_mul (Nat.mul_le_mul_left 16 target) rate
    _ = _ := by
      rw [show B^4=B^3*B from Nat.pow_succ B 3]
      change 16*(B^3*B)*(8*W^3)=W^3*B^3*((16*8)*B)
      ac_rfl

def total (W G H n : Nat) (cells : Nat → List Cell) :=
  ((List.range n).map (fun j => splits W G (H/2^j) (cells j))).sum

theorem allLayers {W R G B H : Nat} (cells : Nat → List Cell) (n : Nat)
    (wp : 0<W) (bp : 0<B) (target : 16*R^2*G≤B^4)
    (root : B*H≤2*W)
    (valid : ∀ j, j<n → ∀ c∈cells j, c.Valid W G (H/2^j) j)
    (mass : ∀ j, j<n → ((cells j).map Cell.actual).sum≤32*R^2) :
    total W G H n cells ≤ 147*B := by
  have sum := geometric 8 (128*B) n (fun j => splits W G (H/2^j) (cells j))
    (fun j hj => layer wp bp target root (valid j hj) (mass j hj))
  unfold total
  omega

theorem sixth {R G B U : Nat} (gap : G≤U^6) (minimal : (B-1)^4<16*R^2*G) :
    min (R^2) B≤2*R*U := by
  by_cases low : R≤U
  · apply Nat.le_trans (Nat.min_le_left _ _)
    rw [Nat.pow_two,Nat.mul_assoc]
    have := Nat.mul_le_mul_left R low
    omega
  · apply Nat.le_trans (Nat.min_le_right _ _)
    apply Nat.le_of_not_gt
    intro big
    have impossible : 16*R^2*G≤(B-1)^4 := by
      calc
        _ ≤ 16*R^2*U^6 := Nat.mul_le_mul_left _ gap
        _ = 16*R^2*(U^4*U^2) := by rw [Nat.pow_add U 4 2]
        _ ≤ 16*R^2*(U^4*R^2) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
        _ = (2*R*U)^4 := by
          rw [Nat.mul_pow,Nat.mul_pow,show R^4=R^2*R^2 from Nat.pow_add R 2 2]
          change _=16*(R^2*R^2)*U^4
          ac_rfl
        _ ≤ _ := Nat.pow_le_pow_left (by omega) _
    omega

#print axioms heavy
#print axioms geometric
#print axioms path
#print axioms charge
#print axioms layer
#print axioms allLayers
#print axioms sixth
end DyadicBudget
