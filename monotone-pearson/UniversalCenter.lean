import UniversalTest
namespace TripleSearch.Universal
open BlockError Coherent CorrelationKernel MarginRaw PatternBound Trace

def localDev (w : Seq) (h : Nat) : Seq :=
  fun j => h*w j-total h w

/-- Squared error after subtracting the local average, in integer units. -/
theorem center (w : Seq) (h : Nat) :
    energy (localDev w h) h ≤ ((h:Int)*h)*energy w h := by
  let S := total h w
  have t : energy (localDev w h) h =
      total h (fun i => ((h:Int)*h)*sq w i - 2*((h:Int)*S)*w i + S*S) := by
    apply congrSum;intro i _
    change (h*w i-S)*(h*w i-S)=_
    rw [Int.sub_mul,Int.mul_sub,Int.mul_sub,
      show (h:Int)*w i*(h*w i)=h*h*sq w i by unfold sq;ac_rfl,
      show (h:Int)*w i*S=h*S*w i by ac_rfl,show S*(h*w i)=h*S*w i by ac_rfl,
      Int.mul_assoc 2]
    omega
  rw [t,Carrier.add,Carrier.sub,PatternBound.left,PatternBound.left,Carrier.flat]
  change _ - 2*((h:Int)*S)*S+_≤_
  rw [Int.mul_assoc 2,Int.mul_assoc (h:Int) S S]
  have := Int.mul_nonneg (show 0≤(h:Int) by omega) (RampEnergy.sqn S)
  unfold energy
  omega

def localAt (w : Seq) (h s j : Nat) := localDev (shift w s) h j

/-- Each row contributes at most h copies of the underlying energy. -/
theorem slide (w : Seq) (h M : Nat) :
    total M (fun s => energy (shift w s) h) ≤ (h:Int)*energy w (M+h) := by
  let f := fun s j => sq w (s+j)
  change total M (fun s => total h (f s)) ≤ _
  rw [swap,←Carrier.flat]
  apply mono;intro j hj
  have t := portion (i:=j) (n:=M) (W:=M+h) w (by omega)
  apply Int.le_trans _ t
  apply mono;intro i _
  simp [f,sq,shift,Nat.add_comm j]

theorem rectangle (w : Seq) (h M : Nat) :
    total M (fun s => energy (localAt w h s) h)
      ≤ (h:Int)*h*(h*energy w (M+h)) := by
  have z := mono M (fun s => energy (localAt w h s) h)
    (fun s => (h:Int)*h*energy (shift w s) h) (fun s _ => center _ _)
  rw [PatternBound.left] at z
  exact Int.le_trans z (Int.mul_le_mul_of_nonneg_left (slide w h M) (RampEnergy.sqn _))

#print axioms center
#print axioms slide
#print axioms rectangle
end TripleSearch.Universal
