import DyadicWork
import DyadicCoin

/-! The slopes of the two signals are charged separately. Their product
    controls both the ordinary mass and the mean collision cost. -/
namespace DyadicSkew
open DyadicBudget DyadicWork BucketTail BucketBudget DyadicOdds DyadicMean DyadicRoutes

/-- Exact integer certificate for the ceiling of twice the geometric mean. -/
def Scale (r s L : Nat) := (L-1)^2<4*(r*s) ∧ 4*(r*s)≤L^2

theorem arithmetic {r s L : Nat} (scale : Scale r s L) : L≤r+s := by
  have am (a b : Nat) (le : a≤b) : 4*(a*b)≤(a+b)^2 := by
    have bnd := Nat.mul_le_mul_left (b-a) le
    rw [Nat.sub_mul,Nat.sub_mul,Nat.mul_comm b a] at bnd
    have low := Nat.mul_le_mul_left a le
    have high := Nat.mul_le_mul_right b le
    rw [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.mul_add,Nat.mul_comm b a]
    omega
  have product : 4*(r*s)≤(r+s)^2 := by
    rcases Nat.le_total r s with rs|sr
    · exact am r s rs
    · rw [Nat.mul_comm r s,Nat.add_comm r s]
      exact am s r sr
  apply Nat.le_of_not_gt
  intro large
  exact Nat.not_le_of_gt scale.1 (Nat.le_trans product
    (Nat.pow_le_pow_left (by omega : r+s≤L-1) 2))

/-- The rounding coefficient 16/3 is attained for r=1, s=3, L=4. -/
theorem rounding {r s L : Nat} (scale : Scale r s L) : 3*L^2≤16*(r*s) := by
  have low := scale.1
  by_cases big : 7≤L
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le big
    rw [show 7+d-1=6+d by omega,Nat.pow_two] at low
    rw [Nat.pow_two]
    simp only [Nat.add_mul,Nat.mul_add] at low ⊢
    omega
  · have cases : L=0 ∨ L=1 ∨ L=2 ∨ L=3 ∨ L=4 ∨ L=5 ∨ L=6 := by omega
    rcases cases with h|h|h|h|h|h|h <;> subst L <;> omega

theorem sharp : Scale 1 3 4 ∧ 3*4^2=16*(1*3) := by
  unfold Scale
  decide

theorem rootBound {r s L B G C : Nat} (scale : Scale r s L)
    (minimal : (B-1)^4<16*L^2*G) (high : 256*(r*s)*G≤3*C^4) :
    B≤C := by
  have price := Nat.mul_le_mul_right G (Nat.mul_le_mul_left 16 (rounding scale))
  rw [show 16*(3*L^2)*G=3*(16*L^2*G) by ac_rfl,
    show 16*(16*(r*s))*G=256*(r*s)*G by rw [←Nat.mul_assoc]] at price
  apply Nat.le_of_not_gt
  intro bad
  have := Nat.pow_le_pow_left (show C≤B-1 by omega) 4
  omega

theorem root86 {r s L B G C : Nat} (scale : Scale r s L)
    (minimal : (B-1)^4<16*L^2*G) (high : 86*r*s*G≤C^4) : B≤C := by
  apply rootBound scale minimal
  rw [Nat.mul_assoc 86,Nat.mul_assoc 86] at high
  rw [Nat.mul_assoc 256]
  omega

theorem root144 {r s L B G C : Nat} (scale : Scale r s L)
    (minimal : (B-1)^4<16*L^2*G) (high : 144*r*s*G≤C^4) : B≤C :=
  root86 scale minimal (Nat.le_trans (Nat.mul_le_mul_right G
    (Nat.mul_le_mul_right s (Nat.mul_le_mul_right r (by decide)))) high)

theorem sixth {r s L B G U : Nat} (scale : Scale r s L) (gap : G≤U^6)
    (minimal : (B-1)^4<16*L^2*G) :
    min (r*s) B≤2*L*U ∧ 2*L*U≤2*(r+s)*U := by
  have := DyadicBudget.sixth gap minimal
  have := scale.2
  exact ⟨by omega,Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (arithmetic scale))⟩

theorem selector {r s L B G U T : Nat} (scale : Scale r s L) (gap : G≤U^6)
    (balanced : 16*L^2*G≤B^4) (minimal : (B-1)^4<16*L^2*G)
    (budget : T≤147*B) :
    (if (r*s)^4<16*L^2*G then r*s else B+8*T)≤2354*L*U := by
  have small := (sixth scale gap minimal).1
  rw [Nat.mul_assoc 2] at small
  rw [Nat.mul_assoc 2354]
  split
  · rename_i low
    have le : r*s≤B := by
      apply Nat.le_of_not_gt
      intro big
      have := Nat.pow_le_pow_left (Nat.le_of_lt big) 4
      omega
    omega
  · rename_i high
    have le : B≤r*s := by
      apply Nat.le_of_not_gt
      intro big
      have := Nat.pow_le_pow_left (show r*s≤B-1 by omega) 4
      omega
    omega

private theorem product {xs ys : List Event} {r s L : Nat}
    (scale : 4*(r*s)≤L^2) (x : sumAbs xs≤4*r) (y : sumAbs ys≤4*s) :
    sumAbs xs*sumAbs ys≤4*L^2 := by
  apply Nat.le_trans (Nat.mul_le_mul x y)
  rw [show 4*r*(4*s)=4*(4*(r*s)) by ac_rfl]
  exact Nat.mul_le_mul_left _ scale

/-- The actual mass summed on a level is at most 8 L^2. -/
theorem bound {W G H r s L B : Nat} {xs ys : List Event}
    {ks : Nat → List Nat} {upper excess : Nat → Nat → Nat} (n : Nat)
    (wp : 0<W) (bp : 0<B) (target : 16*L^2*G≤B^4)
    (root : B*H≤2*W) (scale : 4*(r*s)≤L^2)
    (x : sumAbs xs≤4*r) (y : sumAbs ys≤4*s)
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
      exact Nat.add_le_add (DyadicWork.dominant W G (H/2^j) (ks j)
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
    have := product scale x y
    omega

private theorem sumExcess (draws : List Nat) (a b : Nat → Nat) (x y : Nat) :
    extra draws (fun i => a i+b i) (x+y)≤extra draws a x+extra draws b y := by
  unfold extra
  induction draws with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem absoluteMean {D M h k : Nat} (draws : List Nat) (xs ys : List Event)
    (odds : collisions draws D M)
    (size : ∀ x∈xs, ∀ y∈ys, x.1/(2*h)+y.1/(2*h)<M*D)
    (target : k/(2*h)<M*D) :
    (draws.map (noise h k D M xs ys)).sum*M≤32*(sumAbs xs*sumAbs ys)*draws.length := by
  let val := fun q f => DyadicNoise.mass xs ys (probe h k f q)
  let K := sumAbs xs*(sumAbs ys*(4*draws.length))
  have bill (qs : List Route) :
      extra draws (fun i => (qs.map (fun q => val q (hashed i D M))).sum)
        (qs.map (fun q => val q direct)).sum*M ≤ qs.length*K := by
    induction qs with
    | nil =>
      have null (l : List Nat) : extra l (fun _ => 0) 0=0 := by
        unfold extra
        induction l with
        | nil => rfl
        | cons i l ih => simp only [List.map_cons,List.sum_cons,ih]
      simp only [List.map_nil,List.sum_nil,null,Nat.zero_mul,Nat.zero_le]
    | cons q qs ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      have head := route draws xs ys q odds size target
      apply Nat.le_trans (Nat.mul_le_mul_right _ (sumExcess _ _ _ _ _))
      rw [Nat.add_mul,Nat.add_comm (qs.length*K)]
      exact Nat.add_le_add head ih
  have rel : (draws.map (noise h k D M xs ys)).sum*M≤8*K := by
    simp only [noise,cost,DyadicRoutes.all,ite_true]
    exact bill routes
  rw [show 8*K=32*(sumAbs xs*sumAbs ys)*draws.length by
    unfold K
    change _=(8*4)*(sumAbs xs*sumAbs ys)*draws.length
    ac_rfl] at rel
  exact rel

theorem mean {D M h k : Nat} (draws : List Nat) (xs ys : List Event) {r s L : Nat}
    (odds : collisions draws D M)
    (size : ∀ x∈xs, ∀ y∈ys, x.1/(2*h)+y.1/(2*h)<M*D)
    (target : k/(2*h)<M*D) (scale : 4*(r*s)≤L^2)
    (left : sumAbs xs ≤ 4*r) (right : sumAbs ys ≤ 4*s) :
    (draws.map (noise h k D M xs ys)).sum*M≤128*L^2*draws.length := by
  apply Nat.le_trans (absoluteMean _ xs ys odds size target)
  rw [show 128*L^2=32*(4*L^2) by rw [←Nat.mul_assoc]]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (product scale left right))

theorem third {D M W G B h j k r s L δ : Nat} (xs ys : List Event)
    (dp : ∃ d : Nat, D=2^d) (mp : ∃ m : Nat, M=2^m)
    (wp : 0<W) (bp : 0<B) (slots : 16384*B≤M) (target : 16*L^2*G≤B^4)
    (width : (2*h)*2^j*B≤2*W) (prior : 4*64*G*(2*h)^3*2^j*δ≤W^3)
    (size : ∀ x∈xs, ∀ y∈ys, x.1/(2*h)+y.1/(2*h)<M*D)
    (aim : k/(2*h)<M*D) (scale : 4*(r*s)≤L^2)
    (left : sumAbs xs ≤ 4*r) (right : sumAbs ys ≤ 4*s) :
    3*DyadicRetry.failures W G (2*h) j δ ((odds (M*D)).map (noise h k D M xs ys)) ≤
    (odds (M*D)).length := by
  have budget := mean _ xs ys (DyadicCoin.collisions dp mp (by omega)) size aim scale left right
  have b := DyadicRetry.third (noise:=(odds (M*D)).map (noise h k D M xs ys))
    wp bp slots target width prior (by rwa [List.length_map])
  rwa [List.length_map] at b

#print axioms arithmetic
#print axioms rounding
#print axioms sharp
#print axioms rootBound
#print axioms root86
#print axioms root144
#print axioms sixth
#print axioms selector
#print axioms bound
#print axioms absoluteMean
#print axioms mean
#print axioms third
end DyadicSkew
