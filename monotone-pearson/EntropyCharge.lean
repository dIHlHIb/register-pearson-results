import UniversalTrillion
namespace TripleSearch.Universal
open BlockError Coherent CorrelationKernel MarginRaw PatternBound Trace

/-- A weighted sum of local Bernoulli-divergence lower bounds. Inputs
are scaled uniformly to clear arbitrary rational denominators. -/
theorem chargeTable (ell w r z : Seq) (n : Nat)
    (pay : ∀ i, i<n → 3*(r i*r i)≤2*ell i*w i)
    (ep : ∀ i, i<n → 0≤ell i) (wp : ∀ i, i<n → 0≤w i) :
    3*(inner r z n*inner r z n)≤2*total n ell*inner w (sq z) n := by
  have wp' (i : Nat) (hi : i<n) : 0≤w i*sq z i :=
    Int.mul_nonneg (wp i hi) (RampEnergy.sqn _)
  induction n with
  | zero => simp [inner,total]
  | succ n ih =>
    have a := ih (fun i hi => pay i (by omega)) (fun i hi => ep i (by omega))
      (fun i hi => wp i (by omega)) (fun i hi => wp' i (by omega))
    have b := Int.mul_le_mul_of_nonneg_right (pay n (by omega)) (RampEnergy.sqn (z n))
    rw [show 3*(r n*r n)*(z n*z n)=3*(r n*z n*(r n*z n)) by ac_rfl,
        Int.mul_assoc (2*ell n)] at b
    have c := Lag.glue 3 (2*total n ell) (2*ell n) (inner w (sq z) n)
      (w n*sq z n) (inner r z n) (r n*z n) (by decide)
      (by have := PatternBound.nonneg n ell (fun i hi => ep i (by omega)); omega)
      (by have := ep n (by omega); omega)
      (PatternBound.nonneg n _ (fun i hi => wp' i (by omega))) (wp' n (by omega)) a b
    rw [←Int.mul_add] at c
    exact c

def centered (p : Seq) (d : Int) : Seq := fun i => p i-d

theorem varId (p : Seq) (n : Nat) (d : Int) (avg : total n p=n*d) :
    energy (centered p d) n=energy p n-(n:Int)*(d*d) := by
  have e : energy (centered p d) n =
      total n (fun i => sq p i-2*(d*p i)+d*d) := by
    apply congrSum;intro i _
    simp only [sq,centered,Int.sub_mul,Int.mul_sub,Int.mul_comm _ d];omega
  rw [e,Carrier.add,Carrier.sub,PatternBound.left,PatternBound.left,avg,Carrier.flat,
    Int.mul_left_comm d (n:Int)]
  unfold energy;omega

theorem variance (p : Seq) (n : Nat) (d C : Int) (avg : total n p=n*d)
    (bounds : ∀ i, i<n → 0≤p i ∧ p i≤C) :
    energy (centered p d) n≤n*(d*(C-d)) := by
  have b := mono n (sq p) (fun i => C*p i) (fun i hi =>
    Int.mul_le_mul_of_nonneg_right (bounds i hi).2 (bounds i hi).1)
  rw [PatternBound.left,avg,show C*((n:Int)*d)=n*(d*C) by ac_rfl] at b
  rw [varId p n d avg,Int.mul_sub d,Int.mul_sub (n:Int)]
  unfold energy;omega

#print axioms chargeTable
#print axioms varId
#print axioms variance
end TripleSearch.Universal
