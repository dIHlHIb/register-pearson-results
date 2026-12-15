import SharpPrice
namespace TripleSearch.Lag
open BlockError Coherent CorrelationKernel MarginRaw PatternBound Trace

theorem moment (n h u v : Int) (hp : 1≤h) (lo : 3*h≤2*n)
    (a : 0≤u) (b : 0≤v) (c : u≤h) (d : v≤h) :
    let Y := u*(n-u)+v*(n-v)
    denom h*fee n Y (v-u)≤numerator h*(n*(n*n-1)) := by
  intro Y
  have p : 0≤Y := Int.add_nonneg (Int.mul_nonneg a (by omega)) (Int.mul_nonneg b (by omega))
  by_cases full : 2*h≤n
  · apply long _ _ _ _ hp full p
    rcases Int.le_total u v with e|e
    · unfold Y;rw [Int.add_comm (u*(n-u))]
      exact tailGap n h v u hp full a e d
    rw [show (v-u)*(v-u)=(u-v)*(u-v) by rw [show v-u= -(u-v) by omega,Int.neg_mul_neg]]
    exact tailGap n h u v hp full b e c
  apply middle _ _ _ _ hp lo (by omega) _ p
  · have := RampEnergy.sqn (n-u-v)
    unfold Y
    simp only [Int.sub_mul,Int.mul_sub,Int.mul_comm u n,Int.mul_comm v n,Int.mul_comm v u] at *
    omega
  · have := Int.mul_nonneg (show 0≤h-(v-u) by omega) (show 0≤h+(v-u) by omega)
    generalize v-u=z at this ⊢
    rw [Int.sub_mul,Int.mul_add,Int.mul_add,Int.mul_comm z h] at this
    omega

theorem gram (k d y c s : Int) :
    3*(k*((c*d+s*y)*(c*d+s*y)))≤(k*(d*d)+3*(y*y))*(3*(c*c)+k*(s*s)) := by
  have z := RampEnergy.sqn (3*(y*c)-k*(d*s))
  simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_assoc,
    Int.mul_left_comm s c,Int.mul_left_comm d c,Int.mul_left_comm y c,Int.mul_left_comm d s,
    Int.mul_left_comm y s,Int.mul_left_comm y d,Int.mul_left_comm s k,Int.mul_left_comm y k,
    Int.mul_left_comm d k,Int.mul_left_comm c k,Int.mul_left_comm s 3,Int.mul_left_comm y 3,
    Int.mul_left_comm d 3,Int.mul_left_comm c 3,Int.mul_left_comm k 3,Int.mul_comm s c,
    Int.mul_comm d c,Int.mul_comm y c,Int.mul_comm d s,Int.mul_comm y s,Int.mul_comm y d] at z ⊢
  omega

#print axioms moment
#print axioms gram
end TripleSearch.Lag
