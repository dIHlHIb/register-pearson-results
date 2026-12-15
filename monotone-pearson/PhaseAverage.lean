import PeriodicPair
namespace TripleSearch

namespace PhaseAverage

/-- A phase-preserving lottery. The first two energies have been
added into f, with a common integer normalization for all moments. -/
theorem extrapolate {q l u v a b t f : Int} (pos : 0<q) (hu : 0≤u)
    (hv : 0≤v) (bu : u≤l) (bv : v≤l) (aff : q*t=u*b-v*a)
    (both : 3*(a*a+b*b)≤27*(q*(q*(q*f)))) :
    3*(t*t)≤54*(q*(l*l)*f) := by
  have s := RampEnergy.sqn (u*b+v*a)
  have hu' := Int.mul_le_mul_of_nonneg_right (Int.mul_self_le_mul_self hu bu) (RampEnergy.sqn b)
  have hv' := Int.mul_le_mul_of_nonneg_right (Int.mul_self_le_mul_self hv bv) (RampEnergy.sqn a)
  have diff : (u*b-v*a)*(u*b-v*a)≤2*(l*l*(a*a+b*b)) := by
    simp only [Int.add_mul,Int.sub_mul,Int.mul_add,Int.mul_sub,Int.mul_comm (v*a) (u*b),
      show u*b*(u*b)=u*u*(b*b) by ac_rfl,show v*a*(v*a)=v*v*(a*a) by ac_rfl] at s ⊢
    omega
  rw [←aff] at diff
  have h := Int.mul_le_mul_of_nonneg_left both (RampEnergy.sqn l)
  apply Int.le_of_mul_le_mul_left _ (Int.mul_pos pos pos)
  rw [show q*q*(3*(t*t))=3*((q*t)*(q*t)) by ac_rfl,
      show q*q*(54*(q*(l*l)*f))=54*(l*l*(q*(q*(q*f)))) by ac_rfl]
  rw [Int.mul_left_comm (l*l) 3,Int.mul_left_comm (l*l) 27] at h
  omega

theorem phaseLottery {q l s t f : Int} (pos : 0<q) (long : 128*q≤l)
    (nn : 0≤f) (sum : s*s≤2*(q*f)) (moment : 3*(t*t)≤54*(q*(l*l)*f)) :
    2*(s*s*(l*l-1)+3*(t*t)) ≤ l*(l*l-1)*f := by
  have a := Int.mul_le_mul_of_nonneg_right sum (RampEnergy.sqn l)
  have b := Int.mul_le_mul_of_nonneg_right (show 112*q≤l-1 by omega) (RampEnergy.sqn l)
  have c := Int.mul_le_mul_of_nonneg_left (show 1≤l by omega) (show 0≤l by omega)
  rw [Int.mul_assoc 112,Int.sub_mul,Int.one_mul] at b
  rw [Int.mul_one] at c
  have h : 112*(q*(l*l)) ≤ l*(l*l-1) := by rw [Int.mul_sub,Int.mul_one]; omega
  have e := Int.mul_le_mul_of_nonneg_right h nn
  rw [show 2*(q*f)*(l*l)=2*(q*(l*l)*f) by ac_rfl] at a
  rw [Int.mul_assoc 112] at e
  have := RampEnergy.sqn s
  rw [Int.mul_sub (s*s),Int.mul_one]
  omega

/-- The common scaling factor is r. The length-dependent
and absolute energy bounds are used on different terms. -/
theorem cutLoss {q l E r : Int} (pos : 0<q) (nn : 0≤E)
    (length : l*E≤13*(q*(q*r))) (uniform : E≤4*(q*r)) :
    (l+q-2)*E≤17*(q*(q*r)) := by
  have h := Int.mul_le_mul_of_nonneg_left uniform (Int.le_of_lt pos)
  rw [Int.mul_left_comm q 4] at h
  rw [Int.sub_mul,Int.add_mul]
  omega

theorem residual {q n e : Nat} (pos : 0<q) (short : e*q < 6*q) (fits : e*q≤n*q) :
    e≤5 ∧ e≤n := by
  have a := Nat.lt_of_mul_lt_mul_right short
  have b := Nat.le_of_mul_le_mul_right fits pos
  omega

theorem phaseRank (n i j : Nat) (hi : i<n) (hj : j<n) :
    (n:Int)-1+((i:Int)-j)=(i:Int)+(n-1-j : Nat) ∧
    (n-1-(n-1-j))=j ∧ i+(n-1-j)≤2*n-2 := by omega

/-- Every run closed in the reserved part of a block still fits. -/
theorem closeRun {l q n : Nat} (pos : 0<q) (fits : l+q-1≤n*q) :
    ∃ a, a<q ∧ l+a≤n*q ∧ (l+a)%q=0 := by
  let a := (q-l%q)%q
  have h := Nat.mod_lt l pos
  refine ⟨a,Nat.mod_lt _ pos,by have := Nat.mod_lt (q-l%q) pos; unfold a; omega,?_⟩
  unfold a
  rw [Nat.add_mod, Nat.mod_mod, Nat.add_mod_mod, Nat.add_sub_of_le (Nat.le_of_lt h),Nat.mod_self]

/- Total charge for pairing every text cycle with every template cycle.
The right side includes the block-length denominator. -/
open Coherent CorrelationKernel PatternBound Carrier MarginRaw PieceSigns BlockError
theorem aggregate {q n c : Int} {s t : Nat} (fee len : Seq)
    (h : 0≤total s fee) (p : total s fee≤c)
    (available : 0≤n*q) (fit : total t len≤n*q) :
    total s (fun i => total t (fun j => fee i*len j))≤c*(n*q) := by
  simp only [PatternBound.left,Carrier.factor]
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_left fit h)
    (Int.mul_le_mul_of_nonneg_right p available)

#print axioms extrapolate
#print axioms phaseLottery
#print axioms cutLoss
#print axioms residual
#print axioms phaseRank
#print axioms closeRun
#print axioms aggregate
end PhaseAverage
end TripleSearch
