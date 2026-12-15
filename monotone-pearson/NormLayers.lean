import SubBlock
namespace PatternBound
open Coherent CorrelationKernel MarginRaw BlockError Carrier PieceSigns
variable {V F L a b c d p q G : Int} {W n i j k : Nat} {x y : Seq}

variable {l r u v : Nat} {s : Nat → Bool} {B : Int}

private theorem firstIndex (P : Nat → Prop) (m : Nat) (h : P m) :
    ∃ k, P k ∧ ∀ j, P j → k ≤ j := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases ex : ∃ j, j<m ∧ P j
    · obtain ⟨j,hj,p⟩ := ex
      exact ih j hj p
    · exact ⟨m,h,fun j pj => Nat.le_of_not_gt fun hj => ex ⟨j,hj,pj⟩⟩


private theorem edge (s : Nat → Bool) (i : Nat) : spanCost s i (i+1)≤1 := by
  unfold spanCost
  rw [switches,jump]
  split <;> omega

theorem Profile.nonnegative (h : Profile W n x y s G p q B) : 0≤rate B G := by
  have := h.gp
  have := Int.mul_nonneg h.non (RampEnergy.sqn G)
  unfold rate
  omega

theorem Profile.layers (h : Profile W n x y s G p q B) (lp : 0<L)
    (k : Nat) (lr : l≤r) (endp : r≤n) (short : r-l+(r-l)≤W)
    (low : ∀ i, l≤i → i≤r → L≤varAt W x i)
    (lo : varAt W x l≤4^k*L) (hi : varAt W x r≤4^k*L) :
    spanCost s l r≤((k:Int)+1)*(2*(rate B G+1)) := by
  induction k generalizing l r with
  | zero =>
    simp at lo hi
    have := h.localCost short endp lp (by omega) (by omega)
      (Nat.le_refl l) (Nat.le_refl r) lr low
    have := h.nonnegative
    simp only [Int.natCast_zero,Int.zero_add,Int.one_mul]
    omega
  | succ k ih =>
    let m := (4:Int)^k*L
    have mp : 0<m := Int.mul_pos (Int.pow_pos (by decide)) lp
    rw [Int.pow_succ,Int.mul_comm _ 4,Int.mul_assoc] at lo hi
    change _≤4*m at lo hi
    have pay {u v : Nat} := h.localCost (u:=u) (v:=v) short endp mp lo hi
    rw [Int.natCast_succ,Int.add_mul _ 1,Int.one_mul]
    let P := fun i => l≤i ∧ i≤r ∧ varAt W x i≤m
    have z := h.nonnegative
    by_cases hit : ∃ i, P i
    · obtain ⟨i,t⟩ := hit
      obtain ⟨a,⟨la,ar,ea⟩,first⟩ := firstIndex P i t
      obtain ⟨_,⟨b,⟨lb,br,eb⟩,rfl⟩,last⟩ :=
        firstIndex (fun j => ∃ i, P i ∧ j=r-i) (r-i) ⟨i,t,rfl⟩
      have ab := first b ⟨lb,br,eb⟩
      have part := ih ab (by omega) (by omega) (fun i u v => low _ (by omega) (by omega)) ea eb
      have one : spanCost s l a≤rate B G+1 := by
        by_cases lt : l<a
        · have w := pay (Nat.le_refl l) (v:=a-1) (by omega) (by omega) (by
            intro j small big
            apply Int.le_of_not_gt
            intro wrong
            have := first j ⟨small,by omega,by omega⟩
            omega)
          have t := edge s (a-1)
          rw [Nat.sub_add_cancel (by omega : 1≤a)] at t
          unfold spanCost at *
          omega
        rw [show a=l by omega]
        unfold spanCost; omega
      have two : spanCost s b r≤rate B G+1 := by
        by_cases lt : b<r
        · have w := pay (u:=b+1) (by omega) (Nat.le_refl r) (by omega) (by
            intro j small big
            apply Int.le_of_not_gt
            intro wrong
            have := last (r-j) ⟨j,⟨by omega,big,by omega⟩,rfl⟩
            omega)
          have t := edge s b
          unfold spanCost at *
          omega
        rw [show b=r by omega]
        unfold spanCost; omega
      unfold spanCost at *
      omega
    have whole := pay (Nat.le_refl l) (Nat.le_refl r) lr (by
      intro i a b
      exact Int.le_of_not_gt fun j => hit ⟨i,a,b,Int.le_of_lt j⟩)
    have := Int.mul_nonneg (show 0≤(k:Int)+1 by omega) (show 0≤2*(rate B G+1) by omega)
    omega

#print axioms Profile.layers


theorem Profile.report (h : Profile W n x y s G p q B) (lp : 0<L)
    (k : Nat) (len : n≤W)
    (bound : ∀ i, i≤n → L≤varAt W x i ∧ varAt W x i≤4^k*L) :
    (runs n s:Int)≤((k:Int)+1)*(2*(rate B G+1))+1 := by
  have relation := runCount n s
  have nn := h.nonnegative
  have p := Int.mul_nonneg (show 0≤(k:Int)+1 by omega) (show 0≤2*(rate B G+1) by omega)
  by_cases z : n=0
  · rw [z,switches] at relation
    rw [z]
    split at relation <;> omega
  have piece (l r) (lr : l≤r) (endp : r≤n) (short : r-l+(r-l)≤W) :=
    h.layers lp k lr endp short (fun i _ b => (bound i (by omega)).1)
      (bound l (by omega)).2 (bound r endp).2
  have a := piece 0 (n/2) (by omega) (by omega) (by omega)
  have b := piece (n/2+1) n (by omega) (by omega) (by omega)
  have c := edge s (n/2)
  unfold spanCost at a b c
  rw [switches] at a
  split at relation <;> split at relation <;> omega

theorem finiteProfile (gp : 0<G) (pp : 0≤p) (qp : 0<q) (pq : p≤q)
    (wp : 0<W) (len : n≤W) (lp : 0<L) (yp : 0<cov W y y)
    (bound : ∀ i, i≤n → L≤varAt W x i ∧ varAt W x i≤4^k*L)
    (gap : ∀ i, i≤n → MarginGap.Gap G p q (energy x y W i) (6*prodAt W x y i) ∨
      prodAt W x y i≤0)
    (non : 0≤B) (smooth : tv W y*tv W y≤B*((W:Int)*cov W y y)) :
    (runs n (accepted x y W p q):Int)≤((k:Int)+1)*(2*(rate B G+1))+1 := by
  have h : Profile W n x y (accepted x y W p q) G p q B :=
    ⟨wp,gp,pp,qp,pq,yp,non,smooth,fun i hi => fromGap gp pp qp
      (Int.mul_pos (Int.lt_of_lt_of_le lp (bound _ hi).1) yp) (gap i hi)⟩
  exact h.report lp k len bound

#print axioms Profile.report
#print axioms finiteProfile

end PatternBound
