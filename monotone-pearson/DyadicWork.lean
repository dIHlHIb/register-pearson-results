import DyadicBudget
import BucketBudget

/-! Count requests to the verified convolution oracle. The per-level
    input comprises any subset of the dyadic buckets, without repetition.
    Construction and retries of the oracle are separate costs. -/
namespace DyadicWork
open DyadicBudget BucketTail BucketBudget

def cells (xs ys : List Event) (H : Nat) (ks : Nat → List Nat)
    (upper excess : Nat → Nat → Nat) (j : Nat) :=
  (ks j).map (fun k => Cell.mk (mass (H/2^j) k xs ys) (upper j k) (excess j k))

def realSplits (W G h : Nat) (ks : List Nat) (upper : Nat → Nat) :=
  (ks.filter (fun k => decide (6*W^3<16*G*upper k*h*(h-1)*(h-2)))).length

def totalSplits (W G H n : Nat) (ks : Nat → List Nat) (upper : Nat → Nat → Nat) :=
  ((List.range n).map (fun j => realSplits W G (H/2^j) (ks j) (upper j))).sum

theorem dominant (W G h : Nat) (ks : List Nat) (actual upper excess : Nat → Nat) :
    realSplits W G h ks upper≤
      splits W G h (ks.map (fun k => Cell.mk (actual k) (upper k) (excess k))) := by
  unfold realSplits splits
  induction ks with
  | nil => simp
  | cons k ks ih =>
    have size : 16*G*upper k*h*(h-1)*(h-2)≤16*G*h^3*upper k := by
      rw [Nat.pow_succ,Nat.pow_two,show 16*G*(h*h*h)*upper k=16*G*upper k*h*h*h by ac_rfl]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
    rw [List.filter_cons,List.map_cons,List.filter_cons]
    simp only [decide_eq_true_eq]
    split <;> split <;> (try simp only [List.length_cons]) <;> omega

theorem bound {W G H R B : Nat} {xs ys : List Event}
    {ks : Nat → List Nat} {upper excess : Nat → Nat → Nat} (n : Nat)
    (wp : 0<W) (bp : 0<B) (target : 16*R^2*G≤B^4)
    (root : B*H≤2*W)
    (x : sumAbs xs≤4*R) (y : sumAbs ys≤4*R)
    (unique : ∀ j, j<n → ((ks j).map (fun k => k/(H/2^j))).Nodup)
    (valid : ∀ j, j<n → ∀ k∈ks j,
      upper j k≤mass (H/2^j) k xs ys+8*excess j k ∧
      64*G*(H/2^j)^3*excess j k*2^j≤W^3) :
    totalSplits W G H n ks upper≤147*B := by
  let cs := cells xs ys H ks upper excess
  have real (l : List Nat) :
      (l.map (fun j => realSplits W G (H/2^j) (ks j) (upper j))).sum≤
      (l.map (fun j => splits W G (H/2^j) (cs j))).sum := by
    induction l with
    | nil => simp
    | cons j js ih =>
      rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
      exact Nat.add_le_add (dominant W G (H/2^j) (ks j)
        (fun k => mass (H/2^j) k xs ys) (upper j) (excess j)) ih
  apply Nat.le_trans (real (List.range n))
  apply allLayers cs n wp bp target root
  · intro j hj c hc
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hc
    exact valid j hj k hk
  · intro j hj
    have cap := coarse (H/2^j) (ks j) xs ys (unique j hj)
    unfold cs cells
    rw [List.map_map]
    apply Nat.le_trans cap
    rw [Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul x y))
    rw [Nat.pow_two]
    exact Nat.le_of_eq (by change _=(2*4*4)*(R*R); ac_rfl)

/-- If enumeration is cheaper than the grid, use it. Otherwise include
    B coarse cells and eight requests for every splitting cell. -/
theorem dispatch {R G B U T : Nat}
    (gap : G≤U^6) (minimal : (B-1)^4<16*R^2*G) (budget : T≤147*B) :
    (if R^2≤B then R^2 else B+8*T)≤2354*R*U := by
  have := sixth gap minimal
  rw [Nat.mul_assoc 2354,Nat.mul_assoc 2] at *
  split <;> omega

#print axioms dominant
#print axioms bound
#print axioms dispatch
end DyadicWork
