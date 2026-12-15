import BitCharges
namespace PatternBound.Bounded
open Coherent CorrelationKernel MarginRaw BlockError Carrier PieceSigns
variable {V F L a b c d p q G : Int} {W n i j k : Nat} {x y : Seq}


/-- Unrestricted text, bounded in amplitude. Only the template must
satisfy the variation estimate. -/
structure Levels (W n s a : Nat) (G : Int) (y : Seq) (f : Nat → Nat) where
  X : Nat → Seq
  width : Nat → Nat
  mark : Nat → Nat → Bool
  wp : 0<W
  yp : 0<cov W y y
  parts : Parts y W s
  short : ∀ i, i<n → width i+width i≤W
  leftEnd : ∀ i, i<n → varAt W (X i) 0≤4*(W*(2:Int)^i*2^i)
  rightEnd : ∀ i, i<n → varAt W (X i) (width i)≤4*(W*(2:Int)^i*2^i)
  bounded : ∀ i, i<n → ∀ j, j<width i+W → mag (X i j)≤2^a
  paid : ∀ i, i<n → ∀ k, k<width i → mark i k=true →
    Pays W i (cov W y y) G (forward (prodAt W (X i) y) k)
  count : ∀ i, i<n → (f i:Int)=total (width i) (fun k => one (mark i k))

variable {f : Nat → Nat} {a s g : Nat}

private theorem leEq (x y : Int) (e : x=y) : x≤y := by omega

theorem centeredSquare (x y : Seq) (wp : 0<W) (short : n+n≤W)
    (lo : varAt W x 0≤4*((W:Int)*2^i*2^i))
    (hi : varAt W x n≤4*((W:Int)*2^i*2^i)) (h : Parts y W s) :
    total n (sq (forward (prodAt W x y)))≤
      (W:Int)*cov W y y*(2^i*2^i)*(1280*s) := by
  let z := affine W (total W x) x
  have eq : total n (sq (forward (prodAt W z y)))=
      (W:Int)*W*total n (sq (forward (prodAt W x y))) := by
    rw [←left]
    apply congrSum
    intro j _
    have m (i) : prodAt W z y i=(W:Int)*prodAt W x y i :=
      covL W _ _ (shift x i) y
    simp only [sq,forward,m,←Int.mul_sub]
    ac_rfl
  have t := dotVariation W n z y
  have w := centerBudget x short lo hi
  have b := Int.mul_le_mul (h.bound wp) w (energyPos _ _)
    (Int.le_trans (RampEnergy.sqn _) (h.bound wp))
  apply Int.le_of_mul_le_mul_left _
    (Int.mul_pos (show 0<(W:Int) by omega) (show 0<(W:Int) by omega))
  rw [←eq,show (1280:Int)=16*80 by decide]
  exact Int.le_trans (Int.le_trans t b) (leEq _ _ (by ac_rfl))

theorem Levels.single (h : Levels W n s a G y f) (hi : i<n) :
    (f i:Int)≤5120*s*(G*G) := by
  let D := forward (prodAt W (h.X i) y)
  let M := (W:Int)*cov W y y*(2^i*2^i)
  have pos : 0<(2:Int)^i := Int.pow_pos (by decide)
  have mp : 0<M := Int.mul_pos (Int.mul_pos (by have := h.wp; omega) h.yp) (Int.mul_pos pos pos)
  have gp := Int.mul_nonneg (show (0:Int)≤4 by decide) (RampEnergy.sqn G)
  have step (k) (b : k<h.width i) :
      M*one (h.mark i k)≤4*(G*G)*sq D k := by
    by_cases t : h.mark i k=true
    · rw [one,if_pos t,Int.mul_one]
      exact h.paid i hi k b t
    rw [one,if_neg t,Int.mul_zero]
    exact Int.mul_nonneg gp (RampEnergy.sqn _)
  have e := mono (h.width i) (fun k => M*one (h.mark i k))
    (fun k => 4*(G*G)*sq D k) step
  rw [left,left,←h.count i hi] at e
  have sqb := centeredSquare _ _ h.wp (h.short i hi) (h.leftEnd i hi) (h.rightEnd i hi) h.parts
  apply Int.le_of_mul_le_mul_left _ mp
  rw [show (5120:Int)=4*1280 by decide]
  exact Int.le_trans (Int.le_trans e (Int.mul_le_mul_of_nonneg_left sqb gp))
    (leEq _ _ (by unfold M; ac_rfl))
#print axioms Levels.single


theorem Levels.separated (h : Levels W n s a G y f) (hi : i<n)
    (hj : j<n) (k) (hk : k<h.width j) (hit : h.mark j k=true) :
    2^j*(f i:Int)≤2^a*2^i*(5632*s*(G*G)) := by
  let D := forward (prodAt W (h.X j) y) k
  let z := mag D
  have b := h.paid j hj k hk hit
  have t := sumPay (h.paid i hi) (t:=1) (j:=j)
    (h:=fun _ => true) (v:=fun _ => D) (fun _ _ _ => b)
  rw [←h.count i hi,show total 1 (fun _ => one true)=1 by decide,Int.mul_one,
    show mass 1 (fun _ => D)=z by simp [mass,total,z]] at t
  have wp : 0<(W:Int) := by have := h.wp; omega
  have p : 0<(2:Int)^i := Int.pow_pos (by decide)
  have pre : 0≤(W:Int)*2^i*2^i := Int.le_of_lt (Int.mul_pos (Int.mul_pos wp p) p)
  have low := lowScale _ y h.wp (h.short i hi) pre (h.leftEnd i hi) (h.rightEnd i hi)
  have up : mass (h.width i) (forward (prodAt W (h.X i) y))≤tv W y*(88*(2^i*2^i)) := by
    apply Int.le_of_mul_le_mul_left _ wp
    exact Int.le_trans low (leEq _ _ (by ac_rfl))
  have top : z≤tv W y*2^a := cap (h.X j) y (by
    intro u hu; exact h.bounded j hj u (by omega))
  have tvp : 0≤tv W y := nonneg _ _ (fun _ _ => nn _)
  have pair := Int.mul_le_mul up top (nn _)
    (Int.mul_nonneg tvp (Int.mul_nonneg (by decide) (RampEnergy.sqn _)))
  have v := Int.mul_le_mul_of_nonneg_right (h.parts.bound h.wp)
    (Int.mul_nonneg (Int.mul_nonneg (show (0:Int)≤88 by decide) (RampEnergy.sqn ((2:Int)^i)))
      (show 0≤(2:Int)^a from Int.le_of_lt (Int.pow_pos (by decide))))
  have u := Int.le_trans (Int.le_trans pair (leEq _ _ (by ac_rfl))) v
  have gt := Int.le_trans t (Int.mul_le_mul_of_nonneg_left u
    (Int.mul_nonneg (by decide) (RampEnergy.sqn G)))
  apply Int.le_of_mul_le_mul_left _ (Int.mul_pos (Int.mul_pos wp h.yp) p)
  rw [show (5632:Int)=4*16*88 by decide]
  exact Int.le_trans (leEq _ _ (by ac_rfl)) (Int.le_trans gt (leEq _ _ (by ac_rfl)))
#print axioms Levels.separated


theorem Levels.hit (h : Levels W n s a G y f) (hi : i<n) (pos : f i≠0) :
    ∃ k, k<h.width i ∧ h.mark i k=true := by
  apply Classical.byContradiction
  intro no
  have e := h.count i hi
  have eq : total (h.width i) (fun k => one (h.mark i k))=total (h.width i) (fun _ => 0) := by
    apply congrSum; intro k hk
    exact if_neg (fun t => no ⟨k,hk,t⟩)
  rw [eq,Carrier.flat,Int.mul_zero] at e
  omega

theorem Levels.bound (h : Levels W n s a g y f) :
    VariationBudget.total f n≤(a+2)*(5632*s*(g*g)) := by
  let P := 5632*s*(g*g)
  have localBd (i) (hi : i<n) : f i≤P := by
    have b := h.single hi
    apply Int.ofNat_le.mp
    unfold P
    simp only [Int.natCast_mul,show ((5632:Nat):Int)=5632 by decide]
    rw [Int.mul_assoc] at b ⊢
    have := Int.mul_nonneg (show 0≤(s:Int) by omega) (RampEnergy.sqn (g:Int))
    omega
  have short (r t) (u : r+t≤n) :
      VariationBudget.total (fun i => f (r+i)) t≤t*P := by
    induction t with
    | zero => simp [VariationBudget.total]
    | succ t ih =>
      have := ih (by omega)
      have := localBd (r+t) (by omega)
      rw [VariationBudget.total,Nat.succ_mul]; omega
  suffices ∀ m, m≤n → VariationBudget.total f m≤(a+2)*P from this _ (by omega)
  intro m le
  induction m with
  | zero => simp [VariationBudget.total]
  | succ j ih =>
    by_cases z : f j=0
    · rw [VariationBudget.total,z,Nat.add_zero]; exact ih (by omega)
    obtain ⟨k,hk,hit⟩ := h.hit (by omega) z
    let r := j-a
    have low : VariationBudget.total f r*1≤P := by
      apply ScaleWindow.leftSeries
      intro i hi
      have u := h.separated (i:=i) (by unfold r at hi; omega) (by omega) k hk hit
      have v : 2^j*f i≤2^a*2^i*P := by
        apply Int.ofNat_le.mp
        unfold P
        simp only [Int.natCast_mul,Int.natCast_pow,show ((2:Nat):Int)=2 by decide,
          show ((5632:Nat):Int)=5632 by decide]
        exact u
      apply Nat.le_of_mul_le_mul_left _ (show 0<2^a*2^i from Nat.mul_pos
        (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
      rw [Nat.mul_one,←Nat.mul_assoc,←Nat.pow_add,←Nat.pow_add,
        show a+i+(r-i)=j by unfold r at *; omega]
      rwa [Nat.pow_add]
    rw [Nat.mul_one] at low
    have len : r+(j+1-r)=j+1 := by unfold r; omega
    have t := short r (j+1-r) (by omega)
    have b := Nat.mul_le_mul_right P (show j+1-r≤a+1 by unfold r; omega)
    have e := ScaleWindow.split f r (j+1-r)
    rw [len] at e
    rw [e,Nat.succ_mul]
    omega
#print axioms Levels.bound

end PatternBound.Bounded
