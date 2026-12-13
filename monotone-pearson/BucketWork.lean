import BucketBudget
import BucketCost
import BucketBridge

/-! Exact prefix-query cost. A heavy coarse bin requests both endpoints.
    The initial fine pass reuses those answers at the original width.
    Every subsequent split asks for only the new midpoint. -/
namespace BucketWork
open BucketTail BucketCost BucketBudget BucketBridge

def fineCell (xs ys : List Event) (p : Interval) : Nat × Nat :=
  (p.2-p.1,rangeMass p.2 xs ys-rangeMass p.1 xs ys)

theorem fineCellMass {p : Interval} (xs ys : List Event) (ordered : p.1≤p.2) :
    (fineCell xs ys p).2=fineMass p xs ys := by
  have difference := subExact p.1 (p.2-p.1) xs ys
  rw [Nat.add_sub_of_le ordered] at difference
  change rangeMass p.2 xs ys-rangeMass p.1 xs ys=_
  rw [←difference,Nat.add_sub_cancel_left]
  unfold subMass fineMass charge
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  apply congrArg List.sum
  apply List.map_congr_left
  intro y _
  rw [Nat.add_sub_of_le ordered]
  split <;> rename_i hh <;> simp [hh]

private theorem cap {R : Nat} {xs ys : List Event}
    (x : sumAbs xs≤4*R) (y : sumAbs ys≤4*R) :
    sumAbs xs*sumAbs ys≤16*R^2 := by
  apply Nat.le_trans (Nat.mul_le_mul x y)
  rw [Nat.pow_two]
  exact Nat.le_of_eq (by change _=(4*4)*(R*R); ac_rfl)

theorem coarseBill {W R G B h : Nat} {xs ys : List Event} {ks : List Nat}
    (wp : 0<W) (rp : 0<R) (gp : 0<G) (bp : 0<B) (target : R^3*G≤B^4)
    (x : sumAbs xs≤4*R) (y : sumAbs ys≤4*R)
    (start : h≤(W+B-1)/B) (distinct : (ks.map (fun k => k/h)).Nodup) :
    R*count W G h (ks.map (fun k => coarseMass h k xs ys))≤43*B := by
  apply layer wp rp gp bp target start
  simp only [coarseExact]
  have bound := BucketBudget.coarse h ks xs ys distinct
  rw [Nat.mul_assoc] at bound
  have := cap x y
  omega

def fineHeavy (W G : Nat) (bins : Nat → List Interval) (xs ys : List Event) (n : Nat) :=
  ((List.range n).map (fun j => actualCount W G ((bins j).map (fineCell xs ys)))).sum

theorem fineBill {W R G B : Nat} {xs ys : List Event} {h : Nat → Nat}
    {bins : Nat → List Interval} (n : Nat) (wp : 0<W) (bp : 0<B)
    (target : R^3*G≤B^4) (x : sumAbs xs≤4*R) (y : sumAbs ys≤4*R)
    (start : h 0≤(W+B-1)/B) (halve : ∀ i, h (i+1)≤(h i+1)/2)
    (inside : ∀ j, ∀ p∈bins j, p.1≤p.2 ∧ p.2-p.1≤h j)
    (apart : ∀ j, Disjoint (bins j)) :
    R*fineHeavy W G bins xs ys n≤49*B := by
  let fees := fun j => (bins j).map (fineCell xs ys)
  let m := fun j => (fees j).map Prod.snd
  have mass (j : Nat) : (m j).sum≤32*R^2 := by
    have same : m j=(bins j).map (fun p => fineMass p xs ys) := by
      unfold m fees
      rw [List.map_map]
      exact List.map_congr_left (fun p hp => fineCellMass xs ys (inside j p hp).1)
    rw [same]
    have bound := BucketBudget.fine (bins j) xs ys (apart j)
    have := cap x y
    omega
  have bound := allLayers h m n wp bp target start halve mass
  have le (js : List Nat) : (js.map (fun j => actualCount W G (fees j))).sum≤
      (js.map (fun j => count W G (h j) (m j))).sum := by
    induction js with
    | nil => simp
    | cons j js ih =>
      simp only [List.map_cons,List.sum_cons]
      apply Nat.add_le_add _ ih
      apply dominant
      intro q hq
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
      exact (inside j p hp).2
  exact Nat.le_trans (Nat.mul_le_mul_left _ (le (List.range n))) bound

/-- The initial fine level has width at most h 0, not half that width.
    A separate coarse charge covers the two endpoints of each such bin. -/
def queries (W G t : Nat) (ks : List Nat) (bins : Nat → List Interval)
    (xs ys : List Event) (n : Nat) :=
  2*count W G t (ks.map (fun k => coarseMass t k xs ys))+fineHeavy W G bins xs ys n

theorem adaptive {W R G B U : Nat} {xs ys : List Event} {ks : List Nat}
    {h : Nat → Nat} {bins : Nat → List Interval} (n : Nat)
    (wp : 0<W) (rp : 0<R) (gp : 0<G) (bp : 0<B) (up : 0<U)
    (target : R^3*G≤B^4) (gap : G≤U^5) (minimal : (B-1)^4<R^3*G)
    (x : sumAbs xs≤4*R) (y : sumAbs ys≤4*R)
    (start : h 0≤(W+B-1)/B) (distinct : (ks.map (fun k => k/h 0)).Nodup)
    (halve : ∀ i, h (i+1)≤(h i+1)/2)
    (inside : ∀ j, ∀ p∈bins j, p.1≤p.2 ∧ p.2-p.1≤h j)
    (apart : ∀ j, Disjoint (bins j)) :
    R*queries W G (h 0) ks bins xs ys n≤135*B ∧
    min (R^2) (B+R*queries W G (h 0) ks bins xs ys n)≤136*(R*U) := by
  have coarseCost := coarseBill wp rp gp bp target x y start distinct
  have fineCost := fineBill (G:=G) n wp bp target x y start halve inside apart
  have cost : R*queries W G (h 0) ks bins xs ys n≤135*B := by
    unfold queries
    rw [Nat.mul_add,Nat.mul_left_comm R 2]
    omega
  have := fifth rp up gap minimal
  omega

#print axioms fineCellMass
#print axioms coarseBill
#print axioms fineBill
#print axioms adaptive
end BucketWork
