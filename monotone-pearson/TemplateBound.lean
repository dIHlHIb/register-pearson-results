import MarginChange
namespace PatternBound
open Coherent CorrelationKernel MarginRaw BlockError Carrier PieceSigns
variable {V F L a b c d p q G : Int} {W n i j k : Nat} {x y : Seq}


/-- A direct finite estimate using only the template and the total text energy.
There is no restriction on the number of runs of x. -/
theorem block {s : Nat → Bool} (gp : 0<G) (pp : 0≤p) (qp : 0<q) (pq : p≤q)
    (len : n≤W) (lp : 0<L) (yp : 0<cov W y y)
    (low : ∀ i, i≤n → L≤varAt W x i)
    (gap : ∀ i, i≤n → Margin G p q (energy x y W i) (prodAt W x y i) (s i)) :
    let Y := cov W y y
    let F := total (n+W) (sq x)
    L*Y*(switches n s:Int)≤G*Y*(6*((W:Int)*F))+G*G*(tv W y*tv W y*F) := by
  intro Y F
  have cost := charges (L:=L) (G:=G) n (prodAt W x y) (fee W F x) s Y (by
    intro i hi
    exact charge gp pp qp pq lp yp (low i (by omega)) (low (i+1) (by omega))
      (gap _ (by omega)) (gap _ (by omega)) (varEdge W x i hi))
  exact Int.le_trans cost (Int.add_le_add
    (Int.mul_le_mul_of_nonneg_left (feeBudget x len) (Int.le_of_lt (Int.mul_pos gp yp)))
    (Int.mul_le_mul_of_nonneg_left (dotVariation W n x y) (RampEnergy.sqn G)))

theorem switchesBound {s : Nat → Bool} {B C : Int}
    (gp : 0<G) (pp : 0≤p) (qp : 0<q) (pq : p≤q) (len : n≤W) (lp : 0<L)
    (yp : 0<cov W y y) (low : ∀ i, i≤n → L≤varAt W x i)
    (gap : ∀ i, i≤n → Margin G p q (energy x y W i) (prodAt W x y i) (s i))
    (cost : (W:Int)*total (n+W) (sq x)≤C*L)
    (non : 0≤B) (smooth : tv W y*tv W y≤B*((W:Int)*cov W y y)) :
    (switches n s:Int)≤C*(6*G+B*(G*G)) := by
  let F := total (n+W) (sq x)
  let Y := cov W y y
  have paid := block gp pp qp pq len lp yp low gap
  have h : tv W y*tv W y*F≤B*Y*(C*L) := calc
    _ ≤ B*((W:Int)*Y)*F := Int.mul_le_mul_of_nonneg_right smooth (energyPos _ _)
    _ = B*Y*((W:Int)*F) := by ac_rfl
    _ ≤ _ := Int.mul_le_mul_of_nonneg_left cost (Int.mul_nonneg non (Int.le_of_lt yp))
  apply Int.le_of_mul_le_mul_left _ (Int.mul_pos lp yp)
  apply Int.le_trans paid
  have v := Int.mul_le_mul_of_nonneg_left h (RampEnergy.sqn G)
  have u := Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_left cost
    (by decide : (0:Int)≤6)) (Int.le_of_lt (Int.mul_pos gp yp))
  apply Int.le_trans (Int.add_le_add u v)
  apply (fun {i j : Int} (e : i=j) => (show i≤j by rw [e]; exact Int.le_refl _))
  rw [Int.mul_add C,Int.mul_add (L*_)]
  unfold Y
  congr 1 <;> ac_rfl

theorem raw {B C : Int} (gp : 0<G) (pp : 0≤p) (qp : 0<q) (pq : p≤q)
    (len : n≤W) (lp : 0<L) (yp : 0<cov W y y)
    (low : ∀ i, i≤n → L≤varAt W x i)
    (gap : ∀ i, i≤n → MarginGap.Gap G p q (energy x y W i) (6*prodAt W x y i) ∨
      prodAt W x y i≤0)
    (cost : (W:Int)*total (n+W) (sq x)≤C*L)
    (non : 0≤B) (smooth : tv W y*tv W y≤B*((W:Int)*cov W y y)) :
    (switches n (accepted x y W p q):Int)≤C*(6*G+B*(G*G)) :=
  switchesBound gp pp qp pq len lp yp low
    (fun i hi => fromGap gp pp qp (Int.mul_pos (Int.lt_of_lt_of_le lp (low i hi)) yp)
      (gap i hi)) cost non smooth

#print axioms block
#print axioms raw

end PatternBound
