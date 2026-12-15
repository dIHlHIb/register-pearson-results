import UniversalBound
namespace TripleSearch.Universal
open BlockError Coherent CorrelationKernel MarginRaw PatternBound Trace

/-- A finite upper frame bound on a family of rows of the filter matrix. -/
def combine (R : Nat → Seq) (v : Seq) (m : Nat) : Seq :=
  fun i => total m (fun j => v j*R j i)

def Frame (R : Nat → Seq) (m N : Nat) (B : Int) :=
  ∀ v, energy (combine R v m) N≤B*energy v m

theorem transfer (R : Nat → Seq) (v z : Seq) (m N : Nat) :
    inner (combine R v m) z N = inner v (fun i => inner (R i) z N) m := by
  unfold inner combine
  simp only [←PatternBound.left]
  rw [swap m N (fun j i => v j*(R j i*z i))]
  apply congrSum;intro i _
  rw [Int.mul_comm _ (z i),←PatternBound.left]
  apply congrSum;intro j _
  ac_rfl

theorem bessel (R : Nat → Seq) (v z : Seq) (m N : Nat) (B : Int)
    (bp : 0≤B) (frame : Frame R m N B) (eq : ∀ i, i<m → v i=inner (R i) z N) :
    energy v m≤B*energy z N := by
  have h := Int.le_trans (cs (combine R v m) z N)
    (Int.mul_le_mul_of_nonneg_right (frame v) (energyPos _ _))
  rw [transfer] at h
  have b : inner v (fun i => inner (R i) z N) m=energy v m := by
    apply congrSum;intro i hi
    change v i*inner (R i) z N = v i*v i
    rw [←eq i hi]
  rw [b,Int.mul_comm B,Int.mul_assoc] at h
  by_cases p : 0<energy v m
  · exact Int.le_of_mul_le_mul_left h p
  have w : 0≤energy v m := energyPos _ _
  exact Int.le_trans (by omega) (Int.mul_nonneg bp (energyPos _ _))

def tap (f : Seq) (N j : Nat) : Seq :=
  fun i => if i<j then 0 else if i-j<N then f (i-j) else 0

theorem response (f z : Seq) (j N M : Nat) (fits : j+N≤M) :
    inner (tap f N j) z M=product z f N j := by
  rw [←Nat.add_sub_of_le fits,expand,expand]
  have zero (x y : Seq) (m : Nat) (hz : ∀ i, i<m → x i=0) : inner x y m=0 := by
    have h : inner x y m=total m (fun _ => 0) := by
      apply congrSum;intro i hi;rw [hz i hi,Int.zero_mul]
    rw [h,Carrier.flat,Int.mul_zero]
  rw [zero _ _ _ (by intro i hi; simp [tap,hi]),
    zero (shift (tap f N j) (j+N)) _ _ (by intro i _;simp only [shift,tap];split <;> first | omega | split <;> omega),
    Int.add_zero,Int.zero_add]
  apply congrSum;intro i hi
  simp [tap,shift,hi,show ¬j+i<j by omega,show j+i-j=i by omega]

#print axioms transfer
#print axioms bessel
#print axioms response
end TripleSearch.Universal
