import UniversalToll
namespace TripleSearch.Universal
open BlockError Coherent CorrelationKernel MarginRaw PatternBound Trace

variable {x y : Seq} {L n k : Nat} {P A T : Int}

theorem ledger (c : Limits x L P A T) (ap : Ledger.AP y n k) :
    0≤cost x n k L P T ∧
    2*(inner x y n*inner x y n)≤cost x n k L P T*energy y n := by
  induction ap generalizing x with
  | nil => simp [cost,start,inner,energy,total]
  | @atom y n a d aff => exact ⟨c.atom n,charge c y n a d aff⟩
  | @join y n m k l _ _ u v =>
    have e : cost x (n+m) (k+l) L P T =
        cost x n k L P T + cost (shift x n) m l L P T := by
      unfold cost
      rw [move,Int.natCast_add,Int.add_mul];omega
    rw [e,expand,full]
    obtain ⟨hu,s⟩ := u c
    obtain ⟨hv,t⟩ := v (c.moveBy n)
    exact ⟨Int.add_nonneg hu hv,Lag.glue _ _ _ _ _ _ _ (by decide) hu hv
      (energyPos _ _) (energyPos _ _) s t⟩

/-- An arbitrary number of affine pieces, with only one end charge P. -/
theorem upper (c : Limits x L P A T) (ap : Ledger.AP y n k) :
    2*(inner x y n*inner x y n)≤(k*(P+2*T)+P)*energy y n := by
  have b := c.fee 0
  rw [start] at b
  have e : 0≤energy (shift x n) L := energyPos _ _
  apply Int.le_trans (ledger c ap).2
  apply Int.mul_le_mul_of_nonneg_right _ (energyPos n y)
  unfold cost;omega

def row (z f : Seq) (N : Nat) : Seq := fun i => product z f N i
def contrast (z y f : Seq) (n N : Nat) := total N (fun i => f i*product z y n i)

theorem dual (z y f : Seq) (n N : Nat) :
    contrast z y f n N = inner (row z f N) y n := by
  unfold contrast product inner row product
  simp only [←PatternBound.left]
  rw [swap N n (fun i j => f i*(y j*z (i+j)))]
  apply congrSum;intro j _
  rw [Int.mul_comm _ (y j),←PatternBound.left]
  apply congrSum;intro i _
  rw [Nat.add_comm i j]
  ac_rfl

theorem productBound (z f : Seq) (N : Nat) (c : Limits (row z f N) L P A T)
    (ap : Ledger.AP y n k) :
    let s := contrast z y f n N
    2*(s*s) ≤ (k*(P+2*T)+P)*energy y n := by
  simpa only [dual] using upper c ap

#print axioms ledger
#print axioms upper
#print axioms dual
#print axioms productBound
end TripleSearch.Universal
