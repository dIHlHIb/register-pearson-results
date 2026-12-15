import UniversalCenter
namespace TripleSearch.Universal
open BlockError Coherent CorrelationKernel MarginRaw PatternBound Trace

def diagonal (w : Seq) (h i : Nat) : Seq :=
  fun j => localAt w h (h-j+i) j

def high (w : Seq) (h : Nat) : Seq := fun i => total h (diagonal w h i)

theorem stripes (w : Seq) (h m : Nat) :
    total m (fun i => energy (diagonal w h i) h) ≤
    total (m+h) (fun s => energy (localAt w h s) h) := by
  unfold energy
  rw [swap,swap (m+h)]
  apply mono; intro j _
  exact portion (i:=h-j) (n:=m) (W:=m+h) (fun i => localAt w h i j) (by omega)

/-- High-pass kernel h² times identity minus triangular smoothing,
delayed by h. It contracts energy after division by h². -/
theorem contraction (w : Seq) (h m : Nat) :
    energy (high w h) m ≤ ((h:Int)*h)*(h*h)*energy w (m+h+h) := by
  have a := mono m (sq (high w h))
    (fun i => (h:Int)*energy (diagonal w h i) h)
    (fun i _ => cauchy h (diagonal w h i))
  rw [PatternBound.left] at a
  have b := Int.le_trans (stripes w h m) (rectangle w h (m+h))
  have c := Int.le_trans a (Int.mul_le_mul_of_nonneg_left b (show 0≤(h:Int) by omega))
  apply Int.le_trans c
  have aux {u v : Int} (eq : u=v) : u≤v := by omega
  apply aux
  ac_rfl

theorem differences (w : Seq) (h i : Nat) :
    high w h i = total h (fun j => total h (fun t => w (i+h)-w (i+(h-j+t)))) := by
  apply congrSum;intro j hj
  change (h:Int)*w (h-j+i+j)-total h (shift w (h-j+i)) = _
  rw [Carrier.sub,Carrier.flat,show h-j+i+j=i+h by omega]
  have e : (fun t => w (i+(h-j+t)))=shift w (h-j+i) := by
    funext i;unfold shift;congr 1;omega
  rw [e]

#print axioms stripes
#print axioms contraction
#print axioms differences
end TripleSearch.Universal
