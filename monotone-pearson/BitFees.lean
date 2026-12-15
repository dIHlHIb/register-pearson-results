import BitConcentration
namespace PieceCost
open VariationBudget ScaleWindow
variable {f u m : Nat → Nat} {n r s a i j k e A B : Nat}

theorem loss (x : Nat → Nat) (n a : Nat) :
    2*(a*total x n)≤total (fun i => x i*x i) n+n*(a*a) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have h : 0≤((a:Int)-x n)*(a-x n) := by
      by_cases t : 0≤(a:Int)-x n
      · exact Int.mul_nonneg t t
      exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    simp only [Int.sub_mul,Int.mul_sub,Int.mul_comm (x n) (a:Int)] at h
    have t : 2*(a*x n)≤x n*x n+a*a := by
      apply Int.ofNat_le.mp
      simp only [Int.natCast_mul,Int.natCast_add,show ((2:Nat):Int)=2 by decide]; omega
    rw [total,total,Nat.succ_mul n,Nat.mul_add,Nat.mul_add]; omega

theorem cs (x : Nat → Nat) (n : Nat) :
    total x n*total x n≤n*total (fun i => x i*x i) n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have h := loss x n (x n)
    rw [total,total,Nat.succ_mul,Nat.mul_add,Nat.add_mul,Nat.add_mul,Nat.mul_add,
      Nat.mul_comm (total x n) (x n)]
    omega

theorem addFees (p : ∀ i, i<n → f i*f i≤m i*e) :
    total f n*total f n≤n*(total m n*e) := by
  refine Nat.le_trans (cs _ _) (Nat.mul_le_mul_left _ ?_)
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total,total,Nat.add_mul]
    exact Nat.add_le_add (ih (fun i hi => p i (by omega))) (p n (by omega))

theorem transfer (p : ∀ j, j+1<n → 2*f (j+1)≤f j+2*u (j+1)) :
    total f n≤2*(f 0+total u n) := by
  suffices ∀ k, k<n → total f (k+1)+f k≤2*(f 0+total u (k+1)) by
    cases n with
    | zero => simp [total]
    | succ n => have := this n (by omega); omega
  intro k
  induction k with
  | zero => simp [total]; omega
  | succ k ih =>
    intro h
    have := ih (by omega)
    have := p k h
    rw [total,total.eq_2 u]; omega


/-- f is total cost at a level for one template piece. u charges all
clipped text pieces and pieces that appear in full for the first time.
m counts the latter, so each text piece contributes to m only once. -/
structure Fees (f u m : Nat → Nat) (n r a e : Nat) : Prop where
  cross : Decay f n a (r*e)
  single : ∀ j, j<n → f j*f j≤r*e
  step : ∀ j, j+1<n → 2*f (j+1)≤f j+2*u (j+1)
  fresh : ∀ j, j<n → u j*u j≤(m j+2)*e
  once : total m n≤r

theorem Fees.freshSum (h : Fees f u m n r a e) (b : i+j≤n) :
    let t := total (fun k => u (i+k)) j
    t*t≤j*((r+2*j)*e) := by
  intro t
  refine Nat.le_trans (addFees (n:=j) (m:=fun k => m (i+k)+2)
    (fun k hk => h.fresh _ (by omega))) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ?_))
  have l : total (fun k => m (i+k)+2) j=total (fun k => m (i+k)) j+2*j := by
    clear b
    induction j with
    | zero => simp [total]
    | succ j ih => rw [total,total.eq_2 (fun k => m (i+k)),ih]; omega
  have z := ScaleWindow.split m (i+j) (n-(i+j))
  rw [Nat.add_sub_of_le b,ScaleWindow.split m i] at z
  have := h.once
  omega

theorem plusSq (x y : Nat) : (x+y)*(x+y)≤2*(x*x+y*y) := by
  have l := loss (fun _ => y) 1 x
  simp only [total,Nat.zero_add,Nat.one_mul] at l
  rw [Nat.add_mul,Nat.mul_add,Nat.mul_add,Nat.mul_comm y x]; omega

theorem Fees.window (h : Fees f u m n r a e) (b : i+j≤n) (d : j≤a+1) (rich : a+1≤r) :
    let z := total (fun k => f (i+k)) j
    z*z≤32*((a+1)*(r*e)) := by
  intro z
  by_cases q : j=0
  · simp [z,q,total]
  let t := total (fun k => u (i+k)) j
  have w : z≤2*(f i+t) := transfer (n:=j) (f:=fun k => f (i+k)) (u:=fun k => u (i+k))
    (by intro k hk; simp only [←Nat.add_assoc]; exact h.step _ (by omega))
  have s := Nat.mul_le_mul w w
  rw [show 2*(f i+t)*(2*(f i+t))=4*((f i+t)*(f i+t)) by
    rw [show 4=2*2 by decide]; ac_rfl] at s
  have l : t*t≤(a+1)*(3*r*e) :=
    Nat.le_trans (h.freshSum b) (Nat.mul_le_mul d (Nat.mul_le_mul_right _ (by omega)))
  rw [Nat.mul_assoc 3,Nat.mul_left_comm _ 3] at l
  have p := plusSq (f i) t
  have v := h.single i (by omega)
  have := Nat.mul_le_mul_right (r*e) (show 1≤a+1 by omega)
  rw [Nat.one_mul] at this
  omega


theorem Fees.bound (h : Fees f u m n r a e) (rich : a+1≤r) :
    total f n*total f n≤128*((a+1)*(r*e)) := by
  rcases ScaleWindow.concentrate h.cross with v|⟨i,j,b,d,t⟩
  · have := Nat.mul_le_mul_right (r*e) (show 1≤a+1 by omega)
    rw [Nat.one_mul] at this; omega
  have w := Nat.mul_le_mul t t
  rw [show ∀ x : Nat, 2*x*(2*x)=4*(x*x) from fun x => by
    rw [show 4=2*2 by decide]; ac_rfl] at w
  have l := h.window b d rich
  dsimp only at l; omega

/-- Sum over the template pieces after localizing each one separately.
Their efficient scale windows need not agree. J counts paid edges and
D is the squared normalization after clearing common denominators. -/
theorem mixed {F U M : Nat → Nat → Nat} {E : Nat → Nat} {J D G : Nat}
    (rich : a+1≤r) (pos : 0<D)
    (fees : ∀ i, i<s → Fees (F i) (U i) (M i) n r a (E i))
    (energy : total E s≤4608*D)
    (paid : let z := total (fun i => total (F i) n) s
            J*J*D≤4*(G*G)*(z*z)) :
    J*J≤2359296*((a+1)*r*s*(G*G)) := by
  let B := 128*((a+1)*r)
  have localFee (i) (hi : i<s) : total (F i) n*total (F i) n≤E i*B := by
    unfold B
    exact Nat.le_trans ((fees i hi).bound rich) (Nat.le_of_eq (by ac_rfl))
  have h := Nat.le_trans (addFees localFee)
    (Nat.mul_le_mul_left s (Nat.mul_le_mul_right B energy))
  apply Nat.le_of_mul_le_mul_right _ pos
  refine Nat.le_trans paid (Nat.le_trans (Nat.mul_le_mul_left _ h) (Nat.le_of_eq ?_))
  unfold B
  rw [show 2359296=4*4608*128 by decide]; ac_rfl

#print axioms Fees.window
#print axioms Fees.bound
#print axioms mixed

end PieceCost
