import SharpLength
namespace TripleSearch.Lag
open BlockError Coherent CorrelationKernel MarginRaw PatternBound Trace

theorem grow (a b : Int) (small : 2≤a) (order : a≤b) :
    a*a*a*(b*b-1)≤b*b*b*(a*a-1) := by
  have v := squareMono (by decide) small
  have s := Int.mul_le_mul_of_nonneg_right order (show 0≤a by omega)
  have t := Int.mul_le_mul_of_nonneg_left order (show 0≤b by omega)
  rw [Int.mul_comm b a] at t s
  have u := Int.mul_le_mul_of_nonneg_right (show 4≤a*a by omega) (RampEnergy.sqn b)
  have p := Int.mul_nonneg (show 0≤b-a by omega) (show 0≤a*a*(b*b)-(b*b+a*b+a*a) by omega)
  simp only [Int.mul_sub,Int.sub_mul,Int.mul_add,Int.mul_one,Int.mul_assoc,Int.mul_left_comm b a,
    Int.mul_comm b a] at p ⊢
  omega

theorem midFinal (n h : Int) (from2 : 2≤n) (stop : n≤2*h) (hp : 1≤h) :
    3*(n*n*n)*(9*(h*h)-1)≤4*(16*h*h*h)*(n*n-1) := by
  have hs := squareMono (by decide) hp
  have ns := squareMono (by decide) from2
  have g := grow n (2*h) from2 stop
  have e : 2*h*(2*h)*(2*h)=8*(h*h*h) := by rw [show (8:Int)=2*2*2 by decide];ac_rfl
  rw [e,show 2*h*(2*h)=4*(h*h) by rw [show (4:Int)=2*2 by decide];ac_rfl] at g
  have v : 0≤n*n*n := Int.mul_nonneg (RampEnergy.sqn n) (by omega)
  have t := Int.mul_le_mul_of_nonneg_left (show 3*(9*(h*h)-1)≤8*(4*(h*h)-1) by omega) v
  rw [Int.mul_left_comm _ 3,Int.mul_left_comm _ 8] at t
  have a : 4*(16*h*h*h)*(n*n-1)=8*(8*(h*h*h)*(n*n-1)) := by
    rw [show (16:Int)=2*8 by decide, show (8:Int)=4*2 by decide];ac_rfl
  rw [a,Int.mul_assoc 3]
  omega

theorem medium (n h y d : Int) (lo : 3*h≤2*n)
    (hp : 1≤h) (small : d*d≤h*h) (pos : 0≤y) (moment : 2*y≤n*n-d*d) :
    4*((n*n-1)*(d*d)+3*(y*y))≤3*(n*n)*(n*n) := by
  have u := squareMono (by omega) lo
  rw [show 3*h*(3*h)=9*(h*h) by rw [show (9:Int)=3*3 by decide];ac_rfl,
    show 2*n*(2*n)=4*(n*n) by rw [show (4:Int)=2*2 by decide];ac_rfl] at u
  have r := RampEnergy.sqn d
  have t := Int.mul_nonneg r (show 0≤2*(n*n)-3*(d*d) by omega)
  have v := squareMono (show 0≤2*y by omega) moment
  generalize n*n=A at v t ⊢
  generalize d*d=B at v t r ⊢
  simp only [Int.mul_sub,Int.sub_mul,Int.mul_assoc,Int.mul_left_comm y 2,Int.mul_left_comm B 2,
    Int.mul_left_comm B 3,Int.mul_comm B A,Int.one_mul] at v t ⊢
  omega

#print axioms grow
#print axioms midFinal
#print axioms medium
end TripleSearch.Lag
