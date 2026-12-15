import SharpLarge
namespace TripleSearch.Lag
open BlockError Coherent CorrelationKernel MarginRaw PatternBound Trace

def numerator (h : Int) := 16*h*h*h
def denom (h : Int) := 9*(h*h)-1
def fee (n y d : Int) := (n*n-1)*(d*d)+3*(y*y)

theorem positive (h : Int) (hp : 1≤h) : 0<denom h ∧ 0<numerator h := by
  have := squareMono (by decide) hp
  have p : 0<h := by omega
  exact ⟨by unfold denom;omega,Int.mul_pos (Int.mul_pos (Int.mul_pos (by decide) p) p) p⟩

theorem short (n h : Int) (hp : 1≤h) (small : 2*n≤3*h) :
    n*denom h≤numerator h := by
  have p := Int.mul_le_mul_of_nonneg_right small (Int.le_of_lt (positive h hp).1)
  have z := Int.mul_nonneg (show 0≤h by omega) (RampEnergy.sqn h)
  rw [Int.mul_assoc 2,Int.mul_assoc 3] at p
  have e : h*denom h=9*(h*(h*h))-h := by
    rw [denom,Int.mul_sub,Int.mul_one,Int.mul_left_comm h 9]
  rw [e] at p
  unfold numerator;rw [Int.mul_assoc,Int.mul_assoc 16];omega

theorem middle (n h y d : Int) (hp : 1≤h) (lo : 3*h≤2*n) (stop : n≤2*h)
    (small : d*d≤h*h) (pos : 0≤y) (moment : 2*y≤n*n-d*d) :
    denom h*fee n y d ≤ numerator h*(n*(n*n-1)) := by
  have u := medium n h y d lo hp small pos moment
  have k := Int.mul_le_mul_of_nonneg_right u (Int.le_of_lt (positive h hp).1)
  have t := midFinal n h (by omega) stop hp
  rw [Int.mul_comm (4*_) _,Int.mul_left_comm _ 4,Int.mul_assoc 3 (n*n),
      ←Int.mul_assoc (n*n) n n] at k
  have v := Int.mul_le_mul_of_nonneg_left t (show 0≤n by omega)
  unfold denom at k
  unfold denom fee numerator
  rw [show 3*(n*n*n*n)*(9*(h*h)-1)=n*(3*(n*n*n)*(9*(h*h)-1)) by ac_rfl] at k
  rw [show n*(4*(16*h*h*h)*(n*n-1))=4*(16*h*h*h*(n*(n*n-1))) by ac_rfl] at v
  omega

theorem long (n h y d : Int) (hp : 1≤h) (large : 2*h≤n)
    (p : 0≤y) (gap : (n-h)*(d*d)≤h*(2*h*(n-h)-y)) :
    denom h*fee n y d ≤ numerator h*(n*(n*n-1)) := by
  have u := tailEst n h y d hp large p gap
  have k := Int.mul_le_mul_of_nonneg_left u (Int.le_of_lt (positive h hp).1)
  have v := Int.mul_le_mul_of_nonneg_left (sharp n h hp large).1
    (show 0≤4*(h*h) by have := RampEnergy.sqn h;omega)
  change denom h*fee n y d≤_ at k
  apply Int.le_trans k
  rw [show denom h*(12*(h*h)*((n-h)*(n-h)))=4*(h*h)*(3*(9*(h*h)-1)*((n-h)*(n-h))) by
      unfold denom;rw [show (12:Int)=4*3 by decide];ac_rfl,
    show numerator h*(n*(n*n-1))=4*(h*h)*(4*h*n*(n*n-1)) by
      unfold numerator;rw [show (16:Int)=4*4 by decide];ac_rfl]
  exact v

#print axioms positive
#print axioms short
#print axioms middle
#print axioms long
end TripleSearch.Lag
