import BitTemplate
namespace PatternBound.Bounded
open Coherent CorrelationKernel MarginRaw BlockError Carrier PieceSigns
variable {V F L a b c d p q G : Int} {W n i j k : Nat} {x y : Seq}


open Pulses

theorem floor (wp : 0<W) (pos : 0<cov W x x) : (W:Int)≤4*cov W x x := by
  by_cases b : (W:Int)≤4*cov W x x
  · exact b
  have h (i) (hi : i<W) :
      mag ((W:Int)*x i-total W x)≤2*cov W x x := by
    have u := massPart (i:=i) (n:=1) (W:=W) (center W x) hi
    have v : mass 1 (shift (center W x) i)=mag ((W:Int)*x i-total W x) := by
      simp [mass,total,shift,center,hi]
    rw [v] at u
    exact Int.le_trans u (templateMass wp _)
  have eq (i) (hi : i<W) : x i=x 0 := by
    have r := h i hi
    have t := h 0 wp
    have diff (v) (e : mag v≤2*cov W x x) : -(2*cov W x x)≤v ∧ v≤2*cov W x x := by
      unfold mag at e; split at e <;> omega
    have := diff _ r
    have := diff _ t
    have a := Int.lt_of_mul_lt_mul_left
      (show (W:Int)*x i<(W:Int)*(x 0+1) by rw [Int.mul_add,Int.mul_one]; omega)
      (by omega)
    have c := Int.lt_of_mul_lt_mul_left
      (show (W:Int)*x 0<(W:Int)*(x i+1) by rw [Int.mul_add,Int.mul_one]; omega)
      (by omega)
    omega
  have t := congrSum W x (fun _ => x 0) eq
  have u := congrSum W (fun j => x j*x j) (fun _ => x 0*x 0)
    (by intro i hi; dsimp; rw [eq i hi])
  rw [cov,t,u,Carrier.flat,Carrier.flat,show (W:Int)*(W*(x 0*x 0))=W*x 0*(W*x 0) by
      ac_rfl] at pos
  omega

theorem sign (x y : Seq) (W i : Nat) :
    accepted x y W 0 1 i=true ↔ 0<prodAt W x y i := by
  simp only [accepted,MarginGap.test,Bool.and_eq_true,decide_eq_true_eq,Int.one_mul,Int.mul_zero,
    Int.zero_mul,Int.sub_zero,prodAt]
  constructor
  · intro h; omega
  intro h
  have b : 0<6*cov W (shift x i) y := by omega
  exact ⟨b,Int.mul_pos b b⟩

def level (W i : Nat) := (W:Int)*2^i*2^i

theorem nextLevel (W i : Nat) : level W (i+1)=4*level W i := by
  unfold level; rw [Int.pow_succ,show (4:Int)=2*2 by decide]; ac_rfl

theorem bracket (W : Nat) (v : Int) (u : (W:Int)≤4*v)
    (b : v≤4*level W n) :
    ∃ i, i≤n ∧ level W i≤4*v ∧ v≤4*level W i := by
  induction n with
  | zero => exact ⟨0,by omega,by simpa [level] using u,b⟩
  | succ n ih =>
    by_cases h : v≤4*level W n
    · obtain ⟨i,q,e,t⟩ := ih h
      exact ⟨i,by omega,e,t⟩
    exact ⟨_,Nat.le_refl _,by rw [nextLevel]; omega,b⟩

theorem switchPay (wp : 0<W) (yp : 0<cov W y y)
    (lo : MarginZero x y W (G*G) k) (hi : MarginZero x y W (G*G) (k+1))
    (flip : accepted x y W 0 1 k≠accepted x y W 0 1 (k+1))
    (cap : max (varAt W x k) (varAt W x (k+1))≤4*level W n) :
    ∃ i, i≤n ∧ varAt W x k≤4*level W i ∧ varAt W x (k+1)≤4*level W i ∧
      Pays W i (cov W y y) G (forward (prodAt W x y) k) := by
  let a := prodAt W x y k
  let b := prodAt W x y (k+1)
  have opp : a≤0 ∧ 0<b ∨ b≤0 ∧ 0<a := by
    have t := sign x y W k
    have u := sign x y W (k+1)
    change _ ↔ 0<a at t
    change _ ↔ 0<b at u
    cases e : accepted x y W 0 1 k <;> cases f : accepted x y W 0 1 (k+1) <;>
      simp [e,f] at flip t u <;> omega
  have scale (a b : Int) (order : a≤0) (bpos : 0<b) :
      a*a≤(b-a)*(b-a) ∧ b*b≤(b-a)*(b-a) := by
    have v := Int.mul_self_le_mul_self (show 0≤ -a by omega) (show -a≤b-a by omega)
    rw [Int.neg_mul,Int.mul_neg,Int.neg_neg] at v
    exact ⟨v,Int.mul_self_le_mul_self (by omega) (by omega)⟩
  have sq : a*a≤(b-a)*(b-a) ∧ b*b≤(b-a)*(b-a) := by
    rcases opp with h|h
    · exact scale a b h.1 h.2
    have u := scale b a h.1 h.2
    rw [show a-b= -(b-a) by omega,Int.neg_mul,Int.mul_neg,Int.neg_neg] at u
    exact u.symm
  have g : 0≤G*G := RampEnergy.sqn _
  let v := max (varAt W x k) (varAt W x (k+1))
  have pos : 0<varAt W x k := by
    by_cases z : 0<varAt W x k
    · exact z
    have t := Int.mul_nonpos_of_nonpos_of_nonneg (show varAt W x k≤0 by omega) (Int.le_of_lt yp)
    exact (Int.not_lt.mpr t lo.1).elim
  have t := floor wp pos
  change (W:Int)≤4*varAt W x k at t
  obtain ⟨i,le,l,r⟩ := bracket W v (by unfold v; omega) cap
  have u : v*cov W y y≤G*G*((b-a)*(b-a)) := by
    unfold v; rw [Int.max_def]
    split
    · exact Int.le_trans hi.2 (Int.mul_le_mul_of_nonneg_left sq.2 g)
    exact Int.le_trans lo.2 (Int.mul_le_mul_of_nonneg_left sq.1 g)
  refine ⟨i,le,by unfold v at r; omega,by unfold v at r; omega,?_⟩
  have z := Int.mul_le_mul_of_nonneg_right l (Int.le_of_lt yp)
  rw [Int.mul_assoc 4] at z
  unfold Pays
  rw [show (W:Int)*cov W y y*(2^i*2^i)=level W i*cov W y y by unfold level; ac_rfl,Int.mul_assoc 4]
  exact Int.le_trans z (Int.mul_le_mul_of_nonneg_left u (by decide))
#print axioms switchPay

end PatternBound.Bounded
