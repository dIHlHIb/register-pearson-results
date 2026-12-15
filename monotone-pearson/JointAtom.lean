import JointLag
namespace TripleSearch.Joint
open BlockError Coherent CorrelationKernel MarginRaw PatternBound Trace

theorem validBand (x y : Seq) (bin : binary x) (n : Nat) (a d : Int)
    (aff : ∀ i, i<n+1 → y i=a+i*d) (p : Sample) {D : Int} (ok : Allowed D p) :
    Valid (D*D*total (n+1) (sq y)) (bandAt x y n p) := by
  have ap : Ledger.AP y (n+1) 1 := .atom a d aff
  have u : mag (delta x y (n+1) p)≤(p.h:Int)*amplitude y n :=
    distance x y bin n p.t p.h a d aff
  have v : mag (delta x y (n+1) p)≤area y (n+1) := by
    have l := globalDiff x y bin (n+1) (p.t+p.h) p.t
    have r := globalDiff x y bin (n+1) p.t (p.t+p.h)
    unfold delta mag;split <;> omega
  have t := Int.mul_le_mul_of_nonneg_left u ok.2.1
  rw [←Int.mul_assoc] at t
  exact ⟨Int.mul_nonneg ok.2.1 (nn _),headBound x y bin _ ap p ok,t,
    Int.mul_le_mul_of_nonneg_left v ok.2.1,
    mixed _ _ _ _ _ _ (by omega) (energyPos _ _) ok.2.2.1 (mixedCost y n a d aff)⟩

theorem apartBand (x y : Seq) (n : Nat) {p q : Sample} {b : Int}
    (far : Far b p q) : Apart b (bandAt x y n p) (bandAt x y n q) := by
  have u : 0≤amplitude y n := Int.add_nonneg (nn _) (nn _)
  have v : 0≤area y (n+1) := nonneg _ _ (by intros; exact nn _)
  have a := Int.mul_le_mul_of_nonneg_right far.1 u
  have c := Int.mul_le_mul_of_nonneg_right far.2 v
  rw [Int.mul_assoc (b*b)] at a c
  exact ⟨a,c⟩

def value (x y : Seq) (n : Nat) (l : List Sample) :=
  (l.map (fun p => p.w*delta x y n p)).sum

theorem absolute (x y : Seq) (n : Nat) (l : List Sample) {D : Int}
    (ok : ∀ p ∈ l, Allowed D p) :
    mag (value x y (n+1) l) ≤ mass (l.map (bandAt x y n)) := by
  induction l with
  | nil => simp [value,mass,mag]
  | cons p l ih =>
    have v := ih (fun q hq => ok q (by simp [hq]))
    have wp := (ok p (by simp)).2.1
    have z := Universal.prodMag p.w (delta x y (n+1) p)
    rw [show mag p.w=p.w by unfold mag;split <;> omega] at z
    change mag (p.w*delta x y (n+1) p+value x y (n+1) l)≤
      p.w*mag (delta x y (n+1) p)+mass (l.map (bandAt x y n))
    rw [←z]
    unfold mag at v ⊢
    split at v <;> split <;> split <;> omega

#print axioms validBand
#print axioms apartBand
#print axioms absolute
end TripleSearch.Joint
