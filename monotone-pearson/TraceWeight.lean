import TraceStep
namespace TripleSearch.Trace
open BlockError Coherent CorrelationKernel

open PatternBound MarginRaw

def weigh : Nat → Seq → Int
  | 0, z => z 0
  | j+1, z => (2:Int)^(j+1)*z 0+weigh j (fun i => z (i+1))

theorem weNonneg (z : Seq) (j : Nat) (h : ∀ i, 0≤z i) : 0≤weigh j z := by
  induction j generalizing z with
  | zero => exact h 0
  | succ j ih =>
    rw [weigh]
    exact Int.add_nonneg (Int.mul_nonneg (Int.le_of_lt (dyPos _)) (h 0))
      (ih _ (fun i => h _))

theorem weTriangle (j : Nat) (a b c : Seq)
    (h : ∀ i, c i≤a i+b i) : weigh j c≤weigh j a+weigh j b := by
  induction j generalizing a b c with
  | zero => exact h 0
  | succ j ih =>
    have t := Int.mul_le_mul_of_nonneg_left (h 0) (Int.le_of_lt (dyPos (j+1)))
    rw [Int.mul_add] at t
    have s := ih (fun i => a (i+1)) (fun i => b (i+1)) (fun i => c (i+1)) (fun i => h _)
    rw [weigh,weigh,weigh]
    omega

theorem weCap (j : Nat) (U V : Int) (z : Seq)
    (h : ∀ i, z i≤min ((4:Int)^i*U) V) : weigh j z≤envelope U V j := by
  induction j generalizing U z with
  | zero => simpa [weigh,envelope] using h 0
  | succ j ih =>
    rw [weigh,envelope]
    apply Int.add_le_add
    · apply Int.mul_le_mul_of_nonneg_left _ (Int.le_of_lt (dyPos _))
      simpa using h 0
    · apply ih
      intro i
      simpa only [Int.pow_succ,Int.mul_assoc] using h (i+1)

def jump (x y : Seq) (n : Nat) (s l : Nat → Nat) : Seq :=
  fun i => mag (product x y n (s i+l i)-product x y n (s i))

theorem atomCap (x y : Seq) (bin : binary x) (n j : Nat) (s l : Nat → Nat)
    (within : ∀ i, l i≤4^i) (a d : Int) (aff : ∀ i, i<n+1 → y i=a+i*d) :
    let r := weigh j (jump x y (n+1) s l)
    r*r≤((2:Int)^j*2^j)*36*total (n+1) (sq y) := by
  intro r
  have u : 0≤amplitude y n := Int.add_nonneg (nn _) (nn _)
  have v : 0≤area y (n+1) := nonneg _ _ (by intros; exact nn _)
  have r0 : 0≤r := weNonneg _ _ (fun _ => nn _)
  have cap : r≤envelope (amplitude y n) (area y (n+1)) j := by
    apply weCap
    intro i
    have w : (l i:Int)≤(4:Int)^i := by
      simpa only [Int.natCast_pow,Int.reduceNatCast] using (Int.ofNat_le.mpr (within i))
    have t := Int.le_trans (distance x y bin n (s i) (l i) a d aff)
      (Int.mul_le_mul_of_nonneg_right w u)
    have b := globalDiff x y bin (n+1) (s i) (s i+l i)
    have c := globalDiff x y bin (n+1) (s i+l i) (s i)
    unfold jump
    unfold mag at t ⊢
    split at t <;> split <;> omega
  apply Int.le_trans (squareMono r0 cap)
  apply Int.le_trans (scaleBound _ _ u v j)
  rw [Int.mul_assoc _ 36]
  apply Int.mul_le_mul_of_nonneg_left _ (RampEnergy.sqn _)
  have := mixedCost y n a d aff
  omega

theorem joinCap (k l e f a b c : Int) (k0 : 0≤k) (l0 : 0≤l)
    (e0 : 0≤e) (f0 : 0≤f) (p : a*a≤k*e) (q : b*b≤l*f)
    (z : 0≤c) (h : c≤a+b) : c*c≤(k+l)*(e+f) := by
  have t : 2*(a*b)≤k*f+l*e := by
    apply squareBound (Int.add_nonneg (Int.mul_nonneg k0 f0) (Int.mul_nonneg l0 e0))
    have v := Int.mul_le_mul p q (RampEnergy.sqn _) (by have := RampEnergy.sqn a;omega)
    rw [show a*a*(b*b)=a*b*(a*b) by ac_rfl,
      show k*e*(l*f)=k*f*(l*e) by ac_rfl] at v
    rw [show 2*(a*b)*(2*(a*b))=2*2*(a*b*(a*b)) by ac_rfl]
    have m := RampEnergy.sqn (k*f-l*e)
    generalize k*f=A at v m ⊢
    generalize l*e=B at v m ⊢
    simp only [Int.sub_mul,Int.mul_sub,Int.add_mul,Int.mul_add,Int.mul_comm B A] at m ⊢
    omega
  have g := squareMono z h
  simp only [Int.add_mul,Int.mul_add,Int.mul_comm b a] at g ⊢
  omega

#print axioms weCap
#print axioms atomCap
#print axioms joinCap
end TripleSearch.Trace
