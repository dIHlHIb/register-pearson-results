import UniversalOrthogonal
namespace TripleSearch.Universal
open BlockError Coherent CorrelationKernel MarginRaw PatternBound Trace

def mask (w : Seq) (N h : Nat) : Seq := fun i =>
  total h (fun j => total h (fun t => tap w N h i-tap w N (h-j+t) i))

theorem applyMask (w z : Seq) (N h M : Nat) :
    inner (mask w N h) z M = total h (fun j => total h (fun t =>
      inner (tap w N h) z M-inner (tap w N (h-j+t)) z M)) := by
  let F := fun i j t => (tap w N h i-tap w N (h-j+t) i)*z i
  have eq : inner (mask w N h) z M =
      total M (fun i => total h (fun j => total h (F i j))) := by
    unfold inner mask F
    simp only [Carrier.factor]
  rw [eq,swap M h]
  apply congrSum;intro j _
  rw [swap M h]
  apply congrSum;intro t _
  simp only [F,Int.sub_mul,Carrier.sub,inner]

theorem applyRow (w z : Seq) (N h : Nat) :
    row z (mask w N h) (N+(h+h))=high (row z w N) h := by
  funext i
  change inner (mask w N h) (shift z i) (N+(h+h))=_
  rw [applyMask,differences]
  apply congrSum; intro j hj
  apply congrSum; intro t ht
  rw [response _ _ _ _ _ (by omega),response _ _ _ _ _ (by omega)]
  unfold row product
  simp only [shift,Nat.add_assoc]

theorem tapSum (w : Seq) (N j M : Nat) (fit : j+N≤M) :
    total M (tap w N j)=total N w := by
  have a := response w (fun _ => 1) j N M fit
  simpa only [inner,product,Int.mul_one] using a

theorem zeroMass (w : Seq) (N h : Nat) :
    total (N+(h+h)) (mask w N h)=0 := by
  have e := applyMask w (fun _ => 1) N h (N+(h+h))
  simp only [inner,Int.mul_one] at e
  rw [e]
  have z : total h (fun j => total h (fun t =>
      total (N+(h+h)) (tap w N h)-total (N+(h+h)) (tap w N (h-j+t))))=
      total h (fun _ => total h (fun _ => 0)) := by
    apply congrSum;intro j hj;apply congrSum;intro t ht
    rw [tapSum _ _ _ _ (by omega),tapSum _ _ _ _ (by omega),Int.sub_self]
  rw [z,Carrier.flat,Carrier.flat,Int.mul_zero,Int.mul_zero]

#print axioms applyMask
#print axioms applyRow
#print axioms zeroMass
end TripleSearch.Universal
