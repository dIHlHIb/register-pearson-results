import BitFees
namespace PieceCost
open VariationBudget ScaleWindow
variable {f u m : Nat → Nat} {n r s a i j k e A B : Nat}

/-- For one amplitude band with lower endpoint A and one template
piece. All costs have a common denominator. The two Young estimates
are applied on different energy levels. -/
structure Band (f : Nat → Nat) (n A V L E m : Nat) : Prop where
  pos : 0<A
  shape : V*L≤8*E
  low : ∀ i, i<n → A*f i≤288*2^i*V
  high : ∀ i, i<n → 2^i*f i≤8*A*m*L

variable {V L E : Nat} {M : Nat}

theorem Band.decay (h : Band f n A V L E M) :
    Decay f n 0 (18432*(M*E)) := by
  intro i j ij hj
  have t := Nat.mul_le_mul (h.low i (by omega)) (h.high j hj)
  apply Nat.le_of_mul_le_mul_left _ h.pos
  refine Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans t ?_)
  have p := Nat.mul_le_mul_left (A*2^i*(288*8)*M) h.shape
  rw [Nat.add_zero,show 18432=288*8*8 by decide]
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans p (Nat.le_of_eq (by ac_rfl)))

theorem decaySum (h : Decay f n 0 B) :
    total f n*total f n≤32*B := by
  rcases ScaleWindow.concentrate h with v|⟨i,j,b,d,t⟩
  · exact v
  by_cases z : j=0
  · simp [z,total] at t; simp [t]
  have u := h i i (by omega) (by omega)
  rw [Nat.add_zero] at u
  have l := Nat.le_of_mul_le_mul_left u (show 0<2^i from Nat.pow_pos (by decide))
  rw [show j=1 by omega] at t
  simp only [total,Nat.add_zero,Nat.zero_add] at t
  have w := Nat.mul_le_mul t t
  rw [show 2*f i*(2*f i)=4*(f i*f i) by rw [show 4=2*2 by decide]; ac_rfl] at w
  omega

theorem Band.bound (h : Band f n A V L E M) :
    total f n*total f n≤M*(589824*E) := by
  exact Nat.le_trans (decaySum h.decay) (Nat.le_of_eq (by
    rw [show 589824=32*18432 by decide]; ac_rfl))
#print axioms Band.bound


/-- r counts original pieces and two additional clipped pieces are
allowed per band. There is no dependence on amplitude ratios. -/
theorem alphabetMixed {F : Nat → Nat → Nat → Nat} {A V L E : Nat → Nat}
    {J D G : Nat} (pos : 0<D)
    (bands : ∀ i, i<s → ∀ j, j<k → Band (F i j) n (A j) (V i) (L i) (E i) (m j+2))
    (energy : total E s≤D) (pieces : total m k≤r)
    (paid : let z := total (fun i => total (fun j => total (F i j) n) k) s
            J*J*D≤4*(G*G)*(z*z)) :
    J*J≤2359296*(k*(r+2*k)*s*(G*G)) := by
  have count : total (fun j => m j+2) k≤r+2*k := by
    suffices total (fun j => m j+2) k=total m k+2*k by omega
    clear bands pieces paid
    induction k with
    | zero => simp [total]
    | succ k ih => rw [total,total.eq_2 m,ih]; omega
  let C := 589824*(k*(r+2*k))
  have per (i) (hi : i<s) :
      let t := total (fun j => total (F i j) n) k
      t*t≤E i*C := by
    intro t
    have p := addFees (n:=k) (m:=fun j => m j+2) (f:=fun j => total (F i j) n)
      (fun j hj => (bands i hi j hj).bound)
    refine Nat.le_trans p (Nat.le_trans (Nat.mul_le_mul_left k
      (Nat.mul_le_mul_right _ count)) (Nat.le_of_eq ?_))
    unfold C
    ac_rfl
  have h := Nat.le_trans (addFees (f:=fun i => total (fun j => total (F i j) n) k) per)
    (Nat.mul_le_mul_left s (Nat.mul_le_mul_right C energy))
  apply Nat.le_of_mul_le_mul_right _ pos
  refine Nat.le_trans paid (Nat.le_trans (Nat.mul_le_mul_left _ h) (Nat.le_of_eq ?_))
  unfold C
  rw [show 2359296=4*589824 by decide]; ac_rfl

#print axioms alphabetMixed

end PieceCost
