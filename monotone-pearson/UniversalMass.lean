import UniversalResponse
namespace TripleSearch.Universal
open BlockError Coherent CorrelationKernel MarginRaw PatternBound Trace

variable {w : Seq} {N D h : Nat} {E : Int}

theorem directed (z : Zone w N D E) (fit : h+h≤D) :
    inner (mask w N h) (tap w N h) (N+(h+h))=(h:Int)*(h*E-E) := by
  have small : Zone w N (h+h) E := ⟨z.1,fun i hi => z.2 i (by omega)⟩
  rw [applyMask,←Carrier.flat]
  apply congrSum;intro j hj
  rw [Carrier.sub,Carrier.flat,orthogonal small h h (by omega) (by omega),if_pos rfl]
  congr 1
  have a := single (E:=E) (fun _ => 1) h j hj
  simp only [Int.one_mul] at a
  rw [←a]
  apply congrSum;intro t ht
  rw [orthogonal small h (h-j+t) (by omega) (by omega)]
  split <;> split <;> first | rfl | omega

theorem lower (z : Zone w N D E) (fit : h+h≤D)
    (values : ∀ i, w i=0 ∨ w i=1 ∨ w i= -1) :
    (h:Int)*(h*E-E)≤area (mask w N h) (N+(h+h)) := by
  rw [←directed z fit]
  apply mono;intro i _
  have low (b : Int) (hb : b=0 ∨ b=1 ∨ b= -1) (x : Int) : x*b≤mag x := by
    rcases hb with e|e|e <;> rw [e] <;> simp only [Int.mul_zero,Int.mul_one,Int.mul_neg,mag] <;>
      split <;> omega
  apply low
  unfold tap
  split <;> first | exact Or.inl rfl | split <;> first | exact Or.inl rfl | apply values

theorem localEnergy {x : Seq} (sx : signs x) (z : Zone w N D E) (ep : 0≤E) (s : Nat) :
    energy (shift (row x w N) s) D ≤ E*((N+D:Nat):Int) := by
  have r : Frame (tap w N) D (N+D) E :=
    fun v => by rw [isometry z]; exact Int.le_refl _
  have e (j : Nat) (hj : j<D) :
      shift (row x w N) s j=inner (tap w N j) (shift x s) (N+D) := by
    rw [response _ _ _ _ _ (by omega)]
    unfold shift row product
    simp only [shift,Nat.add_assoc]
  have a := bessel _ _ _ _ _ _ ep r e
  rw [signedEnergy (shift x s) (fun _ => sx _)] at a
  exact a

#print axioms directed
#print axioms lower
#print axioms localEnergy
end TripleSearch.Universal
