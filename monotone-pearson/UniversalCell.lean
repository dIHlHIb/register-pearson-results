import ThreeEnvelope
namespace TripleSearch.Universal
open BlockError Coherent CorrelationKernel MarginRaw PatternBound Trace

def energy (x : Seq) (n : Nat) := total n (sq x)
def inner (x y : Seq) (n : Nat) := total n (fun i => x i*y i)

private theorem ofEq {a b : Int} (eq : a=b) : a≤b := by omega

theorem cs (x y : Seq) (n : Nat) :
    inner x y n * inner x y n ≤ energy x n * energy y n := by
  induction n with
  | zero => simp [energy,inner,total]
  | succ n ih =>
    have h := Lag.glue 1 (energy x n) (x n*x n) (energy y n) (y n*y n)
      (inner x y n) (x n*y n) (by decide) (energyPos _ _)
      (RampEnergy.sqn _) (energyPos _ _) (RampEnergy.sqn _)
      (by rw [Int.one_mul];exact ih) (by rw [Int.one_mul];apply ofEq ;ac_rfl)
    rw [Int.one_mul] at h
    exact h

theorem full (x : Seq) (m n : Nat) :
    energy x (m+n) = energy x m + energy (shift x m) n :=
  splitSum m n (sq x)

theorem expand (x y : Seq) (m n : Nat) :
    inner x y (m+n) = inner x y m + inner (shift x m) (shift y m) n :=
  splitSum m n (fun i => x i*y i)

theorem move (x : Seq) (m n : Nat) : shift (shift x m) n = shift x (m+n) := by
  funext i; simp only [shift,Nat.add_assoc]

theorem start (x : Seq) : shift x 0=x := by
  funext i;simp [shift]

theorem abel (x y : Seq) (n : Nat) (a d : Int)
    (aff : ∀ i, i<n+1 → y i=a+i*d) :
    inner x y (n+1) = total (n+1) x*y n - total n (fun i => total (i+1) x)*d := by
  induction n with
  | zero => simp [inner,total]
  | succ n ih =>
    have h : y (n+1)=y n+d := by
      rw [aff _ (by omega),aff n (by omega),Int.natCast_succ,Int.add_mul,Int.one_mul];omega
    change inner x y (n+1)+x (n+1)*y (n+1)=_
    rw [ih (fun i hi => aff i (by omega)),show total (n+1+1) x=total (n+1) x+x (n+1) from rfl,
      show total (n+1) (fun i => total (i+1) x)= total n (fun i => total (i+1) x)+total (n+1) x from rfl]
    simp only [h,Int.add_mul,Int.mul_add]
    omega

theorem boundMag (x : Seq) (n : Nat) (c : Int)
    (b : ∀ i, i<n → mag (x i)≤c) :
    mag (total n x)≤n*c := by
  induction n with
  | zero => simp [total,mag]
  | succ n ih =>
    have u := ih (fun i hi => b i (by omega))
    have v := b n (by omega)
    rw [total,Int.natCast_succ,Int.add_mul,Int.one_mul]
    unfold mag at u v ⊢
    split at u <;> split at v <;> split <;> omega

theorem prodMag (x y : Int) : mag (x*y)=mag x*mag y := by
  apply Int.le_antisymm
  · apply squareBound (Int.mul_nonneg (nn _) (nn _))
    rw [Lag.sqmag,show mag x*mag y*(mag x*mag y)=mag x*mag x*(mag y*mag y) by ac_rfl,
      Lag.sqmag,Lag.sqmag]
    apply ofEq ;ac_rfl
  apply squareBound (nn _)
  rw [Lag.sqmag,show mag x*mag y*(mag x*mag y)=mag x*mag x*(mag y*mag y) by ac_rfl,
    Lag.sqmag,Lag.sqmag]
  apply ofEq ;ac_rfl

#print axioms cs
#print axioms abel
#print axioms boundMag
#print axioms prodMag
end TripleSearch.Universal
