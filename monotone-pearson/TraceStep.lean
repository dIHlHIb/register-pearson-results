import TraceAmplitude
namespace TripleSearch.Trace
open BlockError Coherent CorrelationKernel

open PatternBound MarginRaw
def binary (x : Seq) := ∀ i, x i=0 ∨ x i=1
def product (x y : Seq) (n i : Nat) := total n (fun j => y j*x (i+j))

theorem globalDiff (x y : Seq) (bin : binary x) (n i j : Nat) :
    product x y n i-product x y n j≤area y n := by
  unfold product area
  rw [←Carrier.sub]
  apply mono
  intro k _
  rcases bin (i+k) with h|h <;> rcases bin (j+k) with g|g <;>
    simp only [h,g,Int.mul_zero,Int.mul_one,mag] <;> split <;> omega

theorem nextDiff (x y : Seq) (n i : Nat) (a d : Int)
    (aff : ∀ j, j<n+1 → y j=a+j*d) :
    product x y (n+1) (i+1)-product x y (n+1) i =
      y n*x (i+1+n)-y 0*x i-d*total n (fun j => x (i+1+j)) := by
  have t : total n (fun j => y (1+j)*x (i+(1+j))) =
      product x y n (i+1)+d*total n (fun j => x (i+1+j)) := by
    rw [product,←PatternBound.left,←Carrier.add]
    apply congrSum; intro j hj
    rw [aff _ (by omega),aff _ (by omega),Int.natCast_add,Int.natCast_one,
      Int.add_mul 1,Int.one_mul,Nat.add_assoc,←Int.add_mul,show a+(d+j*d)=a+j*d+d by omega]
  unfold product at *
  rw [total,Nat.add_comm n 1,splitSum,t]
  simp only [total,Nat.add_zero,Int.zero_add,Nat.add_assoc]
  omega

theorem step (x y : Seq) (bin : binary x) (n i : Nat) (a d : Int)
    (aff : ∀ j, j<n+1 → y j=a+j*d) :
    mag (product x y (n+1) (i+1)-product x y (n+1) i)≤amplitude y n := by
  let q := total n (fun j => x (i+1+j))
  have p : 0≤q := nonneg _ _ (by intro j _; rcases bin (i+1+j) with h|h <;> omega)
  have lim : q≤n := by
    have t := mono n (fun j => x (i+1+j)) (fun _ => 1)
      (by intro j _;change x (i+1+j)≤1;rcases bin (i+1+j) with h|h <;> omega)
    rwa [Carrier.flat,Int.mul_one] at t
  have b : y n-y 0=d*n := by
    rw [aff n (by omega),aff 0 (by omega),Int.mul_comm d,Int.natCast_zero,Int.zero_mul];omega
  have term : (0≤d*q ∧ d*q≤y n-y 0) ∨ (d*q≤0 ∧ y n-y 0≤d*q) := by
    rw [b]
    by_cases h : 0≤d
    · exact .inl ⟨Int.mul_nonneg h p,Int.mul_le_mul_of_nonneg_left lim h⟩
    have u := Int.mul_nonneg (show 0≤-d by omega) p
    have v := Int.mul_le_mul_of_nonneg_left lim (show 0≤-d by omega)
    simp only [Int.neg_mul] at u v
    omega
  rw [nextDiff x y n i a d aff]
  unfold q at term
  rcases bin (i+1+n) with h|h <;> rcases bin i with g|g <;>
    simp only [h,g,Int.mul_zero,Int.mul_one,amplitude,mag] <;>
    split <;> split <;> split <;> omega

theorem distance (x y : Seq) (bin : binary x) (n i l : Nat) (a d : Int)
    (aff : ∀ j, j<n+1 → y j=a+j*d) :
    mag (product x y (n+1) (i+l)-product x y (n+1) i)≤(l:Int)*amplitude y n := by
  induction l with
  | zero => simp [mag]
  | succ l ih =>
    have t := step x y bin n (i+l) a d aff
    rw [←Nat.add_assoc,Int.natCast_succ,Int.add_mul,Int.one_mul]
    unfold mag at ih t ⊢
    split at t <;> split at ih <;> split <;> omega

#print axioms globalDiff
#print axioms nextDiff
#print axioms step
#print axioms distance
end TripleSearch.Trace
