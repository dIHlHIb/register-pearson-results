import UniversalFilter
namespace TripleSearch.Universal
open BlockError Coherent CorrelationKernel MarginRaw PatternBound Trace

variable {N L : Nat} {g z y : Seq} {B T : Int}

theorem cancel (sz : signs z) (l : g 0=0) (r : g N=0) (i n : Nat) :
    mag (total n (shift (row z (diff g) N) i))≤2*area (shift g 1) N := by
  let F := product z (shift g 1) N
  have u (m : Nat) :
      total m (shift (row z (diff g) N) i)=F i-F (i+m) := by
    induction m with
    | zero => simp [total]
    | succ m ih =>
      rw [total,ih,shift,difference z g N _ l r,←Nat.add_assoc]
      unfold F;omega
  rw [u n]
  have a : mag (F i)≤area (shift g 1) N := absProd _ _ sz _ _
  have b : mag (F (i+n))≤area (shift g 1) N := absProd _ _ sz _ _
  unfold mag at a b ⊢
  split at a <;> split at b <;> split <;> omega

theorem test (sz : signs z) (l : g 0=0) (r : g N=0) (bp : 0≤B) (tp : 0≤T)
    (frame : Frame (tap (diff g) N) (L+L) (N+(L+L)) B)
    (pay : 48*((2*area (shift g 1) N)*(2*area (shift g 1) N))≤(L:Int)*T) :
    Limits (row z (diff g) N) L (B*((N+(L+L):Nat):Int)) (2*area (shift g 1) N) T := by
  refine ⟨?_,tp,pay,?_,cancel sz l r⟩
  · have h : 0≤area (shift g 1) N := PatternBound.nonneg _ _ (fun _ _ => nn _)
    omega
  intro i
  have e (j : Nat) (hj : j<L+L) :
      shift (row z (diff g) N) i j =
      inner (tap (diff g) N j) (shift z i) (N+(L+L)) := by
    rw [response _ _ _ _ _ (by omega)]
    unfold shift row product
    simp only [shift,Nat.add_assoc]
  have a := bessel _ _ _ _ _ _ bp frame e
  rw [signedEnergy (shift z i) (fun _ => sz _)] at a
  exact a

/-- Finite bound uniform over the binary text and over all affine templates. -/
theorem universal {k n : Nat} (sz : signs z) (l : g 0=0) (r : g N=0)
    (bp : 0≤B) (tp : 0≤T)
    (frame : Frame (tap (diff g) N) (L+L) (N+(L+L)) B)
    (pay : 48*((2*area (shift g 1) N)*(2*area (shift g 1) N))≤(L:Int)*T)
    (ap : Ledger.AP y n k) :
    let s := contrast z y (diff g) n N
    let P := B*((N+(L+L):Nat):Int)
    2*(s*s)≤(k*(P+2*T)+P)*energy y n :=
  productBound z _ N (test sz l r bp tp frame pay) ap

#print axioms cancel
#print axioms test
#print axioms universal
end TripleSearch.Universal
