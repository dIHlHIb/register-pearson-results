import UniversalCell
namespace TripleSearch.Universal
open BlockError Coherent CorrelationKernel MarginRaw PatternBound Trace

theorem longBound (x y : Seq) (n : Nat) (a d A : Int) (ap : 0≤A)
    (aff : ∀ i, i<n+1 → y i=a+i*d) (lim : ∀ i, mag (total i x)≤A) :
    mag (inner x y (n+1)) ≤ 2*A*amplitude y n := by
  let s := total n (fun i => total (i+1) x)
  have p := Int.mul_le_mul_of_nonneg_right (lim (n+1)) (nn (y n))
  have q : mag s*mag d≤n*A*mag d :=
    Int.mul_le_mul_of_nonneg_right (boundMag _ n A (fun i _ => lim _)) (nn _)
  rw [←prodMag] at p
  have h : (n:Int)*mag d=mag (y n-y 0) := by
    rw [aff n (by omega),aff 0 (by omega),show a+(n:Int)*d-(a+(0:Nat)*d)=n*d by simp; omega,
      prodMag,show mag n=n by unfold mag;split <;> omega]
  have u : mag (y n-y 0)≤amplitude y n := by
    unfold amplitude mag;split <;> split <;> split <;> omega
  rw [←prodMag,Int.mul_comm _ A,Int.mul_assoc,h] at q
  have z := Int.le_trans q (Int.mul_le_mul_of_nonneg_left u ap)
  have v := Int.le_trans p (Int.mul_le_mul_of_nonneg_left
    (show mag (y n)≤amplitude y n by unfold amplitude;have := nn (y 0);omega) ap)
  rw [abel x y n a d aff,Int.mul_assoc]
  change mag (total (n+1) x*y n-s*d)≤_
  unfold mag at z v ⊢
  split at z <;> split at v <;> split <;> omega

theorem tailPrice (x y : Seq) (n : Nat) (a d A T : Int) (ap : 0≤A)
    (aff : ∀ i, i<n+1 → y i=a+i*d) (lim : ∀ i, mag (total i x)≤A)
    (pay : 48*(A*A) ≤ ((n+1:Nat):Int)*T) :
    inner x y (n+1)*inner x y (n+1)≤T*energy y (n+1) := by
  let N := ((n+1:Nat):Int)
  let U := amplitude y n
  let f := inner x y (n+1)
  have b : mag f≤2*A*U := longBound x y n a d A ap aff lim
  have c := Int.mul_le_mul b b (nn _) (Int.le_trans (nn _) b)
  rw [Lag.sqmag] at c
  apply Int.le_of_mul_le_mul_left _ (show 0<N by unfold N;omega)
  have t := Int.mul_le_mul_of_nonneg_left c (show 0≤N by unfold N;omega)
  rw [show N*(2*A*U*(2*A*U))=4*((A*A)*(N*(U*U))) by
    rw [show (4:Int)=2*2 by decide];ac_rfl] at t
  have h := Int.mul_le_mul_of_nonneg_left (amplitudeCost y n a d aff)
    (Int.mul_nonneg (show (0:Int)≤4 by decide) (RampEnergy.sqn A))
  change 4*(A*A)*(N*(U*U)) ≤ 4*(A*A)*(12*energy y (n+1)) at h
  rw [Int.mul_assoc 4, show 4*(A*A)*(12*energy y (n+1))=48*(A*A)*energy y (n+1) by
    rw [show (48:Int)=4*12 by decide];ac_rfl] at h
  rw [←Int.mul_assoc N T]
  exact Int.le_trans (Int.le_trans t h)
    (Int.mul_le_mul_of_nonneg_right pay (energyPos (n+1) y))

#print axioms longBound
#print axioms tailPrice
end TripleSearch.Universal
