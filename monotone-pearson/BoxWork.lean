import BoxCertificate
import DyadicRetry

/-! Scalar work estimates. The unit is the absolute mass error per round.
    All bounds use natural numbers; charges can be multiplied by a common
    denominator before applying the inequalities. -/
namespace BoxWork

theorem bins {B V T Y : Nat} (weights energy : List Nat)
    (aligned : weights.length=energy.length)
    (exact : weights.sum=V) (cap : energy.sum≤Y)
    (heavy : ∀ i, ∀ hi : i<weights.length,
      T < weights[i] ∧ weights[i]*weights[i] ≤ B*energy[i]'(by omega)) :
    weights.length*(T+1)*(T+1)≤V*(T+1) ∧ V*(T+1)≤B*Y := by
  subst V
  suffices weights.length*(T+1)≤weights.sum ∧ weights.sum*(T+1)≤B*energy.sum by
    exact ⟨Nat.mul_le_mul_right _ this.1,Nat.le_trans this.2 (Nat.mul_le_mul_left B cap)⟩
  clear cap
  induction weights generalizing energy with
  | nil => simp
  | cons w l ih =>
    cases energy with
    | nil => simp at aligned
    | cons h es =>
      have eq : l.length=es.length := by simpa using aligned
      obtain ⟨a,b⟩ := heavy 0 (by simp)
      simp only [List.getElem_cons_zero] at a b
      have uw := Nat.le_trans (Nat.mul_le_mul_left w (show T+1≤w by omega)) b
      have sub := ih es eq (by
        intro i hi
        simpa only [List.getElem_cons_succ] using heavy (i+1) (by simp [hi]))
      simp only [List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_mul,Nat.mul_add] at sub uw ⊢
      omega

theorem active {D k V L : Nat} (l : List Nat)
    (live : ∀ x∈l, D≤40*x) (bound : l.sum≤2*(L*V)) (size : k=l.length) :
    k*D≤80*(L*V) := by
  rw [size]
  have aux : l.length*D≤40*l.sum := by
    clear size bound
    induction l with
    | nil => simp
    | cons x l ih =>
      have a := live x (by simp)
      have b := ih (fun y hy => live y (by simp [hy]))
      simp only [List.length_cons,List.sum_cons,Nat.succ_mul,Nat.mul_add]
      omega
  omega

/-- Apply after rounding T down. B L² is controlled by the number
    of disjoint long blocks and their squared norm. -/
theorem oneSide {V L B T Y P X : Nat}
    (binsum : V*(T+1)≤B*Y) (ramps : B*(L*L)≤4*P*X) :
    (L*V)*(L*(T+1))≤4*P*X*Y := by
  calc
    _ = (V*(T+1))*(L*L) := by ac_rfl
    _ ≤ (B*Y)*(L*L) := Nat.mul_le_mul_right _ binsum
    _ = B*(L*L)*Y := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ ramps

theorem twoSides {V L B A P Q X Y : Nat}
    (pos : 0<B) (order : A≤B) (short : V*V≤A*Q*Y)
    (ramps : B*(L*L)≤4*P*X) :
    (L*V)*(L*V)≤4*P*Q*X*Y := by
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    _ = (B*(L*L))*(V*V) := by ac_rfl
    _ ≤ (4*P*X)*(B*Q*Y) := Nat.mul_le_mul ramps
      (Nat.le_trans short (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ order)))
    _ = _ := by ac_rfl

theorem balance {p s G : Nat} (h : s≤p*G*G) :
    s*s≤p*s*G*G := by
  exact Nat.le_trans (Nat.mul_le_mul_right s h) (Nat.le_of_eq (by ac_rfl))

theorem converse {p s G : Nat} (h : p*G*G≤s) :
    (p*G*G)*(p*G*G)≤p*s*G*G := by
  exact Nat.le_trans (Nat.mul_le_mul_left _ h) (Nat.le_of_eq (by ac_rfl))

theorem retry {M L V unit : Nat} (noise : List Nat)
    (budget : M*noise.sum≤32*(L*V)*noise.length)
    (width : 64*(L*V)≤M*(unit+1)) (pos : 0<M) :
    2*(noise.filter (fun e => decide (unit<e))).length≤noise.length := by
  let bad := (noise.filter (fun e => decide (unit<e))).length
  have markov : bad*(unit+1)≤noise.sum := by
    unfold bad
    clear budget
    induction noise with
    | nil => simp
    | cons e es ih =>
      by_cases gt : unit<e
      · simp only [List.filter_cons,decide_eq_true gt,if_true,List.length_cons,
          List.sum_cons,Nat.succ_mul]
        omega
      · simp only [List.filter_cons,decide_eq_false gt,Bool.false_eq_true,
          if_false,List.sum_cons]
        omega
  by_cases zero : L*V=0
  · rw [zero] at budget
    have := Nat.le_of_mul_le_mul_left
      (show M*noise.sum≤M*0 by simpa using budget) pos
    have ge := Nat.mul_le_mul_left bad (show 1≤unit+1 by omega)
    rw [Nat.mul_one] at ge
    change 2*bad≤_
    omega
  apply Nat.le_of_mul_le_mul_left _ (show 0<32*(L*V) from Nat.mul_pos (by decide) (by omega))
  calc
    _ = 64*(L*V)*bad := by change _=32*2*(L*V)*bad; ac_rfl
    _ ≤ M*(unit+1)*bad := Nat.mul_le_mul_right _ width
    _ = M*(bad*(unit+1)) := by ac_rfl
    _ ≤ M*noise.sum := Nat.mul_le_mul_left _ markov
    _ ≤ _ := budget

#print axioms bins
#print axioms active
#print axioms oneSide
#print axioms twoSides
#print axioms balance
#print axioms converse
#print axioms retry
end BoxWork
