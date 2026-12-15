import UniversalZone
namespace TripleSearch.Universal
open BlockError Coherent CorrelationKernel MarginRaw PatternBound Trace

variable {N D : Nat} {w : Seq} {E : Int}

theorem tapBelow (z : Zone w N D E) (i j : Nat) (le : i≤j) (fit : j≤D) :
    inner (tap w N j) (tap w N i) (N+D) = if i=j then E else 0 := by
  rw [response _ _ _ _ _ (by omega)]
  have e : product (tap w N i) w N j=Trains.corr w N (j-i) := by
    apply congrSum;intro k _
    rw [tap,if_neg (by omega),show j+k-i=k+(j-i) by omega]
    split
    · rfl
    · rw [z.1 (k+(j-i)) (by omega)]
  rw [e,z.2 _ (by omega)]
  split <;> split <;> first | rfl | omega

theorem symm (x y : Seq) (n : Nat) : inner x y n=inner y x n := by
  apply congrSum;intro i _;rw [Int.mul_comm]

theorem orthogonal (z : Zone w N D E) (i j : Nat) (hi : i≤D) (hj : j≤D) :
    inner (tap w N j) (tap w N i) (N+D) = if i=j then E else 0 := by
  rcases Nat.le_total i j with h|h
  · exact tapBelow z i j h hj
  rw [symm,tapBelow z j i h hi]
  split <;> split <;> first | rfl | omega

theorem single (v : Seq) (n j : Nat) (hj : j<n) :
    total n (fun i => v i*(if i=j then E else 0))=v j*E := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [total]
    by_cases h : n=j
    · rw [if_pos h,h]
      have t : total j (fun i => v i*(if i=j then E else 0))=total j (fun _ => 0) := by
        apply congrSum;intro i hi
        rw [if_neg (by omega),Int.mul_zero]
      rw [t,Carrier.flat,Int.mul_zero,Int.zero_add]
    · rw [if_neg h,Int.mul_zero,Int.add_zero,ih (by omega)]

theorem isometry (z : Zone w N D E) (v : Seq) :
    energy (combine (tap w N) v D) (N+D) = E*energy v D := by
  let R := tap w N
  change inner (combine R v D) (combine R v D) (N+D)=_
  rw [transfer,energy,←PatternBound.left]
  apply congrSum;intro j hj
  change v j*inner (R j) (combine R v D) (N+D)=E*(v j*v j)
  rw [symm,transfer]
  have t : inner v (fun i => inner (R i) (R j) (N+D)) D=v j*E := by
    rw [←single v D j hj]
    apply congrSum;intro i hi
    change v i*inner (tap w N i) (tap w N j) (N+D)=_
    rw [symm,orthogonal z i j (by omega) (by omega)]
  rw [t];ac_rfl

#print axioms tapBelow
#print axioms orthogonal
#print axioms single
#print axioms isometry
end TripleSearch.Universal
