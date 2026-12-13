import TwoBit

/-! In the small-error range a valid common floor quantizer cannot
wrap. Its parameters must obey the error budget used by TwoBit.Grid,
regardless of the decoder. -/
namespace GridConverse
open Counting

private theorem stepTotal (t a u v : Nat) : count t (DetUpper.step a u v) =
    min t a * u + (t-a)*v := by
  induction t with
  | zero => simp [count]
  | succ t ih =>
    rw [count,ih]
    by_cases h : t<a
    · simp only [DetUpper.step,if_pos h,Nat.min_eq_left (by omega : t≤a),
        Nat.min_eq_left (by omega : t+1≤a),Nat.sub_eq_zero_of_le (by omega : t≤a),
        Nat.sub_eq_zero_of_le (by omega : t+1≤a),Nat.zero_mul,Nat.add_zero,Nat.succ_mul]
    · simp only [DetUpper.step,if_neg h,Nat.min_eq_right (by omega : a≤t),
        Nat.min_eq_right (by omega : a≤t+1)]
      rw [show t+1-a=(t-a)+1 by omega,Nat.succ_mul]
      omega

private theorem collision {t n D M : Nat} (enc : Nat → Nat → Nat) (d : Nat → Nat)
    (ok : DetUpper.Works t n D M enc d) (x y : Nat → Nat)
    (hx : ∀ i, i<t → x i≤n) (hy : ∀ i, i<t → y i≤n)
    (eq : count t (fun i => enc i (x i)) % M = count t (fun i => enc i (y i)) % M) :
    count t x ≤ count t y + 2*D := by
  have h := (ok x hx).1
  have k := (ok y hy).2
  rw [eq] at h
  omega

/-- Fill l slots of value at each coordinate until the target is spent. -/
private def fill (l u i : Nat) := min l (u-i*l)

private theorem fillTotal (k l u : Nat) : count k (fill l u)=min u (k*l) := by
  induction k with
  | zero => simp [count]
  | succ k ih =>
    rw [count,ih,Nat.succ_mul]
    unfold fill
    omega

theorem necessary (t n D a g M : Nat) (ha : a≤t) (hg : 0<g) (hp : 0<M)
    (small : 4*D<t*n) (d : Nat → Nat) (ok : DetUpper.Works t n D M (DetUpper.code a g) d) :
    a*(g-1)+(t-a)*n ≤ 2*D ∧ a*(n/g)+1 ≤ M := by
  let zero : Nat → Nat := fun _ => 0
  let low := DetUpper.step a (min n (g-1)) n
  have eqLow : (fun i => DetUpper.code a g i (low i)) =
      (fun i => DetUpper.code a g i (zero i)) := by
    funext i
    by_cases active : i<a
    · simp [DetUpper.code,low,DetUpper.step,active,zero,Nat.div_eq_of_lt
        (by omega : min n (g-1)<g)]
    · simp [DetUpper.code,active]
  have fitLow (i : Nat) (_ : i<t) : low i≤n := by simp [low,DetUpper.step]; split <;> omega
  have budget := collision _ d ok low zero fitLow (fun _ _ => Nat.zero_le _)
    (by rw [eqLow])
  change count t (DetUpper.step a (min n (g-1)) n) ≤ count t (fun _ => 0)+2*D at budget
  rw [stepTotal,Nat.min_eq_right ha,Counting.const,Nat.mul_zero,Nat.zero_add] at budget
  have gsmall : g≤n := by
    apply Nat.le_of_not_gt
    intro large
    rw [Nat.min_eq_left (by omega : n≤g-1),← Nat.add_mul,show a+(t-a)=t by omega] at budget
    omega
  rw [Nat.min_eq_right (by omega : g-1≤n)] at budget
  refine ⟨budget,?_⟩
  let l := n/g
  let K := a*l
  change K+1≤M
  by_cases noWrap : K<M
  · omega
  let u := K%M
  have remBound : 2*u≤K := by
    have quotient : 1≤K/M := (Nat.le_div_iff_mul_le hp).mpr (by omega)
    have prodBound := Nat.mul_le_mul_left M quotient
    have split := Nat.mod_add_div K M
    have rem := Nat.mod_lt K hp
    unfold u
    omega
  have feasible : g*l≤n := Nat.mul_div_le n g
  let x := fun i => g * fill l u i
  have fx (i : Nat) (_ : i<t) : x i≤n := by
    exact Nat.le_trans (Nat.mul_le_mul_left g (Nat.min_le_left _ _)) feasible
  have cost : count t (fill l u)=u := by
    rw [fillTotal,Nat.min_eq_left]
    exact Nat.le_trans (Nat.mod_le K M) (Nat.mul_le_mul_right l ha)
  have encx : (fun i => DetUpper.code a g i (x i)) = fill l u := by
    funext i
    by_cases active : i<a
    · simp [DetUpper.code,active,x,Nat.mul_div_cancel_left _ hg]
    · have enough := Nat.mul_le_mul_right l (show a≤i by omega)
      have used : u ≤ i*l := Nat.le_trans (Nat.mod_le K M) enough
      simp [DetUpper.code,active,fill,Nat.sub_eq_zero_of_le used]
  have enctop : count t (fun i => DetUpper.code a g i n) = K := by
    change count t (DetUpper.step a l 0) = K
    rw [stepTotal,Nat.min_eq_right ha,Nat.mul_zero,Nat.add_zero]
  have same : count t (fun i => DetUpper.code a g i n)%M =
      count t (fun i => DetUpper.code a g i (x i))%M := by
    rw [enctop,encx,cost,Nat.mod_eq_of_lt (show u<M from Nat.mod_lt K hp)]
  have compare := collision _ d ok (fun _ => n) x (fun _ _ => Nat.le_refl _) fx same
  change count t (fun _ => n) ≤ count t (fun i => g * fill l u i)+2*D at compare
  rw [Counting.const,Counting.scale,cost] at compare
  have full : g*K≤t*n := by
    calc
      g*K = a*(g*l) := by unfold K; ac_rfl
      _ ≤ a*n := Nat.mul_le_mul_left _ feasible
      _ ≤ t*n := Nat.mul_le_mul_right _ ha
  have half := Nat.mul_le_mul_left g remBound
  rw [Nat.mul_left_comm g 2] at half
  omega

theorem gridWitness (t n D a g M : Nat) (ha : a≤t) (hg : 0<g) (hp : 0<M)
    (small : 4*D<t*n) (d : Nat → Nat) (ok : DetUpper.Works t n D M (DetUpper.code a g) d) :
    TwoBit.Grid t n D (a*(n/g)+1) ∧ a*(n/g)+1≤M := by
  have proof := necessary t n D a g M ha hg hp small d ok
  exact ⟨TwoBit.grid t n D a g ha hg proof.1,proof.2⟩

#print axioms necessary
#print axioms gridWitness
end GridConverse
