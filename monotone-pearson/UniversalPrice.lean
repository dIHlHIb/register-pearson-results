import UniversalTail
namespace TripleSearch.Universal
open BlockError Coherent CorrelationKernel MarginRaw PatternBound Trace

def scale (h : Nat) : Int := ((h:Int)*h)*(h*h)

theorem highSlide (w : Seq) (i h : Nat) :
    shift (high w h) i=high (shift w i) h := by
  funext j
  change high w h (i+j)=_
  rw [differences,differences]
  simp only [shift,Nat.add_assoc]

theorem highToll {w : Seq} {h L : Nat} {P R T : Int}
    (localE : ∀ s, energy (shift w s) (L+L+h+h)≤P)
    (rp : 0≤R) (price : (h:Int)*P≤R*R) (tp : 0≤T)
    (pay : 192*(R*R)≤(L:Int)*T) :
    Limits (high w h) L (scale h*P) ((h:Int)*(h*(2*R))) (scale h*T) := by
  have hp : 0≤(h:Int) := by omega
  have sp : 0≤scale h := RampEnergy.sqn _
  refine ⟨Int.mul_nonneg hp (Int.mul_nonneg hp (by omega)),Int.mul_nonneg sp tp,?_,?_,?_⟩
  · have c := Int.mul_le_mul_of_nonneg_left pay sp
    rw [show scale h*(192*(R*R)) =
          48*((h:Int)*(h*(2*R))*(h*(h*(2*R)))) by
          rw [show (192:Int)=48*2*2 by decide];unfold scale;ac_rfl,
        Int.mul_left_comm (scale h) (L:Int)] at c
    exact c
  · intro s
    rw [highSlide]
    exact Int.le_trans (contraction _ _ _)
      (Int.mul_le_mul_of_nonneg_left (localE s) sp)
  exact highSum (massBound localE rp price (by omega))

theorem highPrice {w y : Seq} {n k h L : Nat} {P R T : Int}
    (localE : ∀ s, energy (shift w s) (L+L+h+h)≤P)
    (rp : 0≤R) (price : (h:Int)*P≤R*R) (tp : 0≤T)
    (pay : 192*(R*R)≤(L:Int)*T) (ap : Ledger.AP y n k) :
    let u := inner (high w h) y n
    2*(u*u) ≤ scale h*(k*(P+2*T)+P)*energy y n := by
  have a := upper (highToll localE rp price tp pay) ap
  rw [show scale h*(k*(P+2*T)+P)=k*(scale h*P+2*(scale h*T))+scale h*P by
    rw [Int.mul_add (scale h),Int.mul_left_comm (scale h) (k:Int),Int.mul_add,
      Int.mul_left_comm (scale h) 2]]
  exact a

#print axioms highSlide
#print axioms highToll
#print axioms highPrice
end TripleSearch.Universal
