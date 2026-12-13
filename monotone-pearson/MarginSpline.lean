import SplineTail
import PieceSigns

namespace MarginSpline
open CorrelationKernel SparseReadout PieceSigns

def prefixMass (v : Seq) (A n : Nat) : Nat :=
  ((List.range n).map (fun i => min (A+1) (v i).natAbs)).sum

private theorem snocN (l : List Nat) (x : Nat) : (l++[x]).sum=l.sum+x := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih,Nat.add_assoc]

private theorem snocI (l : List Int) (x : Int) : (l++[x]).sum=l.sum+x := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih,Int.add_assoc]

theorem massStep (v : Seq) (A n : Nat) :
    prefixMass v A (n+1) = prefixMass v A n + min (A+1) (v n).natAbs := by
  simp [prefixMass,List.range_succ,snocN]

theorem massMono (v : Seq) (A : Nat) {i j : Nat} (le : i≤j) :
    prefixMass v A i≤prefixMass v A j := by
  induction j with
  | zero => simp [show i=0 by omega]
  | succ j ih =>
    by_cases eq : i=j+1
    · rw [eq]; exact Nat.le_refl _
    rw [massStep]
    have := ih (by omega)
    omega

theorem noHit (v : Seq) (A : Nat) {i j : Nat} (lt : i<j)
    (z : prefixMass v A j≤prefixMass v A i) : v i=0 := by
  have bound := massMono v A lt
  rw [massStep] at bound
  omega

def keep (f : Seq) (L : Nat) : Seq :=
  fun j => if j≤L then d4 f j else 0

def frozen (f : Seq) (L : Nat) : Seq := conv (keep f L) cubic

private theorem cubicOff (j : Nat) (pos : 0<j) : d4 cubic j=0 := by
  rcases j with _|j
  · omega
  rcases j with _|j
  · decide
  rcases j with _|j
  · decide
  rcases j with _|j
  · decide
  simp only [d4,d2,d,prev,cubic,Int.natCast_succ,Int.add_mul,Int.mul_add,Int.mul_one,Int.one_mul]
  omega

theorem flat (f : Seq) (L : Nat) (i : Nat) (hi : L<i) :
    d4 (frozen f L) i=0 := by
  have transfer : d4 (frozen f L) = conv (keep f L) (d4 cubic) := by
    unfold d4 d2 frozen
    rw [d_conv_right,d_conv_right,d_conv_right,d_conv_right]
  rw [transfer,conv_eq_sum]
  have off (l : List Nat) (le : ∀ j∈l, j≤i) :
      (l.map (fun j => keep f L j*d4 cubic (i-j))).sum=0 := by
    induction l with
    | nil => rfl
    | cons j l ih =>
      have hj := le j (by simp)
      have h := ih (fun k hk => le k (by simp [hk]))
      simp only [List.map_cons,List.sum_cons,h,Int.add_zero]
      by_cases old : j≤L
      · rw [cubicOff _ (by omega),Int.mul_zero]
      · simp [keep,old]
  exact off _ (fun j hj => Nat.le_of_lt_succ (List.mem_range.mp hj))

theorem degree (f : Seq) (a o i : Nat) (low : o≤i) :
    derivative 4 (fun j => frozen f (a+o) (a+j)) i=0 := by
  have hh := flat f (a+o) (a+i+4) (by omega)
  simp only [derivative,forward,d4,d2,d,prev,Nat.add_assoc] at *
  exact hh

private theorem kernel (h i : Nat) (age : i<h) : (cubic i).natAbs ≤ 6*h^3 := by
  rw [show cubic i=(((i+1)*(i+2)*(i+3):Nat):Int) by simp [cubic]]
  change (i+1)*(i+2)*(i+3)≤_
  calc
    _ ≤ (h*(2*h))*(3*h) := Nat.mul_le_mul
      (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    _ = 6*h^3 := by rw [Nat.pow_succ,Nat.pow_two]; change _=(2*3)*_; ac_rfl

private theorem partialBound (f : Seq) (A h L k n : Nat) (stop : k<L+h)
    (size : n≤k+1)
    (budget : prefixMass (d4 f) A (k+1)≤prefixMass (d4 f) A (L+1)+A) :
    (((List.range n).map (fun j => d4 f j*cubic (k-j))).sum-
      ((List.range n).map (fun j => keep f L j*cubic (k-j))).sum).natAbs ≤
      (prefixMass (d4 f) A n-prefixMass (d4 f) A (L+1))*(6*h^3) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have tail := ih (by omega)
    rw [List.range_succ,List.map_append,List.map_append]
    simp only [List.map_cons,List.map_nil,snocI]
    by_cases old : n≤L
    · have := massMono (d4 f) A (show n≤L+1 by omega)
      rw [show keep f L n = d4 f n by simp [keep,old]]
      rw [Nat.sub_eq_zero_of_le this,Nat.zero_mul] at tail
      omega
    have prior := massMono (d4 f) A (show L+1≤n by omega)
    have post := massMono (d4 f) A size
    rw [massStep (d4 f) A n] at post ⊢
    have small : min (A+1) (d4 f n).natAbs=(d4 f n).natAbs := by omega
    rw [show keep f L n=0 by simp [keep,old],Int.zero_mul,Int.add_zero,small]
    rw [show prefixMass (d4 f) A n+(d4 f n).natAbs-prefixMass (d4 f) A (L+1)=
      prefixMass (d4 f) A n-prefixMass (d4 f) A (L+1)+(d4 f n).natAbs by omega,Nat.add_mul]
    have tri (u v w : Int) : (u+v-w).natAbs≤(u-w).natAbs+v.natAbs := by
      rw [show u+v-w=(u-w)+v by omega]
      exact Int.natAbs_add_le _ _
    apply Nat.le_trans (tri ..)
    rw [Int.natAbs_mul]
    exact Nat.add_le_add tail (Nat.mul_le_mul_left _ (kernel h (k-n) (by omega)))

theorem error (f : Seq) (A h L k : Nat) (stop : k<L+h)
    (budget : prefixMass (d4 f) A (k+1)≤prefixMass (d4 f) A (L+1)+A) :
    (6*f k-frozen f L k).natAbs≤A*(6*h^3) := by
  rw [reconstruct,frozen,conv_eq_sum]
  exact Nat.le_trans (partialBound f A h L k (k+1) stop (Nat.le_refl _) budget)
    (Nat.mul_le_mul_right _ (by omega))

#print axioms degree
#print axioms error
end MarginSpline
