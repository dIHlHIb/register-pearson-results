import CarrierCertificate
namespace PatternBound
open Coherent CorrelationKernel MarginRaw BlockError Carrier PieceSigns
variable {V F L a b c d p q G : Int} {W n i j k : Nat} {x y : Seq}


theorem mono (n : Nat) (f g : Seq) (le : ∀ i, i<n → f i≤g i) : total n f≤total n g := by
  induction n with
  | zero => exact Int.le_refl _
  | succ n ih =>
    rw [total,total]
    exact Int.add_le_add (ih (fun i h => le i (by omega))) (le _ (by omega))

theorem nonneg (n : Nat) (f : Seq) (ge : ∀ i, i<n → 0≤f i) : 0≤total n f := by
  have := mono n (fun _ => 0) f ge
  simpa only [Carrier.flat,Int.mul_zero] using this

theorem energyPos (n : Nat) (f : Seq) : 0≤total n (sq f) :=
  nonneg _ _ (fun _ _ => RampEnergy.sqn _)

theorem portion (x : Seq) (len : i+n≤W) :
    total n (sq (shift x i))≤total W (sq x) := by
  have a := energyPos i x
  have b := energyPos (W-(i+n)) (shift x (i+n))
  have eq := splitSum (i+n) (W-(i+n)) (sq x)
  rw [Nat.add_sub_of_le len,splitSum] at eq
  change total W (sq x)=total i (sq x)+total n (sq (shift x i))+
    total (W-(i+n)) (sq (shift x (i+n))) at eq
  omega

theorem left (n : Nat) (f : Seq) (a : Int) :
    total n (fun i => a*f i)=a*total n f := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,total,ih,Int.mul_add]

theorem swap (n m : Nat) (f : Nat → Seq) :
    total n (fun i => total m (f i))=total m (fun j => total n (fun i => f i j)) := by
  induction n with
  | zero => simp [total,Carrier.flat]
  | succ n ih =>
    rw [total,ih]
    exact (Carrier.add m (fun j => total n fun i => f i j) (f n)).symm

def mag (a : Int) := if a<0 then -a else a

theorem nn (a : Int) : 0≤mag a := by unfold mag; split <;> omega

theorem cross (a b x y : Int) : 2*((a*x)*(b*y))≤mag a*mag b*(x*x+y*y) := by
  have u := RampEnergy.sqn (x-y)
  have v := RampEnergy.sqn (x+y)
  simp only [Int.sub_mul,Int.mul_sub,Int.add_mul,Int.mul_add,Int.mul_comm y x] at u v
  have plus : 2*(x*y)≤x*x+y*y := by omega
  have minus : -(2*(x*y))≤x*x+y*y := by omega
  have z := Int.mul_nonneg (nn a) (nn b)
  have t := Int.mul_le_mul_of_nonneg_left plus z
  have w := Int.mul_le_mul_of_nonneg_left minus z
  rw [show 2*(a*x*(b*y))=a*b*(2*(x*y)) by ac_rfl]
  unfold mag at t w ⊢
  by_cases ha : a<0 <;> by_cases hb : b<0 <;> simp only [ha,hb,if_true,if_false,Int.neg_mul,Int.mul_neg,Int.neg_neg] at t w ⊢ <;> omega


theorem crossSum (n : Nat) (a b : Int) (x y : Seq)
    (u : total n (sq x)≤F) (v : total n (sq y)≤F) :
    total n (fun i => (a*x i)*(b*y i))≤mag a*mag b*F := by
  have t := mono n (fun i => 2*((a*x i)*(b*y i)))
    (fun i => mag a*mag b*(sq x i+sq y i)) (fun i _ => cross a b (x i) (y i))
  rw [left,left,Carrier.add] at t
  have z := Int.mul_nonneg (nn a) (nn b)
  have w := Int.mul_le_mul_of_nonneg_left (Int.add_le_add u v) z
  rw [Int.mul_add _ F F] at w
  omega

theorem bilinear (n m : Nat) (f g : Nat → Seq) (u v : Seq)
    (pay : ∀ j, j<m → ∀ k, k<m → total n (fun i => f i j*g i k)≤u j*v k*F) :
    total n (fun i => total m (f i)*total m (g i))≤total m u*total m v*F := by
  have p (j) (hj : j<m) :
      total n (fun i => f i j*total m (g i))≤u j*total m v*F := by
    have t := mono m (fun k => total n fun i => f i j*g i k) (fun k => u j*v k*F)
      (pay j hj)
    rw [factor,left,←swap n m (fun i k => f i j*g i k)] at t
    simpa only [left] using t
  have z := mono m (fun j => total n fun i => f i j*total m (g i))
    (fun j => u j*total m v*F) p
  rw [factor,factor,←swap n m (fun i j => f i j*total m (g i))] at z
  simpa only [factor] using z

/-- Discrete Young inequality on a finite strip with all shifts in bounds. -/
theorem young (n W : Nat) (x y : Seq) :
    total n (fun i => let a := total (W+1) (fun j => y j*x (i+j)); a*a) ≤
      total (W+1) (fun j => mag (y j))*total (W+1) (fun j => mag (y j))*total (n+W) (sq x) := by
  let f := fun i j => y j*x (i+j)
  apply bilinear n (W+1) f f
  intro j hj k hk
  have fee (j) (h : j<W+1) : total n (sq (fun i => x (i+j)))≤total (n+W) (sq x) := by
    have t := portion (i:=j) (n:=n) (W:=n+W) x (by omega)
    rw [show (fun i => x (i+j))=shift x j from funext (fun i => by simp [shift,Nat.add_comm])]
    exact t
  exact crossSum n _ _ _ _ (fee j hj) (fee k hk)

#print axioms young

end PatternBound
