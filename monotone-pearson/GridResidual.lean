import GridAnchor
import BinaryYoung
import BoxCertificate

namespace GridSearch
open Coherent CorrelationKernel MarginRaw BlockError Carrier PieceSigns PatternBound PatternBound.Bounded
variable {x y u v a b : Seq} {n i j k w h t e : Nat}

def localCost (h : Nat) (x z : Seq) : Seq := fun j =>
  dist h (shift x (h*j)) (fun _ => z (h*j))

theorem localBound (x z : Seq) (h k : Nat) :
    total k (localCost h x z) ≤ toll h k x z := by
  have p : total k (localCost h x z) ≤ dist (h*k) x z + (h:Int)*walk z (h*k) := by
    unfold dist Bounded.mass walk
    rw [chunks,chunks h k (fun i => mag (z i-z (i+1))),←left,←Carrier.add]
    apply mono
    intro i _
    have a := driftBlock h (shift x (h*i)) (shift z (h*i))
    simp only [localCost,dist,Bounded.mass,blocks,walk,shift,Nat.add_zero,Nat.add_assoc] at *
    exact a
  have a := Int.mul_nonneg (show (0:Int)≤h by omega) (nn (z 0))
  have b := Int.mul_nonneg (show (0:Int)≤h by omega) (nn (z (h*k)))
  unfold toll lengthTV
  rw [Int.mul_add,Int.mul_add]; omega

theorem blockApprox (x z : Seq) (h i : Nat) :
    mag (blocks h x i-sample h z i) ≤ localCost h x z i := by
  unfold blocks sample localCost
  rw [←Carrier.flat h,←Carrier.sub]
  exact magSum _ _

theorem compressedTV (x z : Seq) (h k : Nat)
    (tail : blocks h x k=0) (stop : z (h*k)=0) :
    lengthTV (blocks h x) k ≤ 3*toll h k x z := by
  have e : dist (k+1) (blocks h x) (sample h z) ≤ toll h k x z := by
    unfold dist Bounded.mass
    dsimp only
    rw [total,tail,show sample h z k=(h:Int)*z (h*k) by rfl]
    simp only [stop,Int.mul_zero,Int.sub_zero,show mag 0=0 by decide,Int.add_zero]
    exact Int.le_trans (mono _ _ _ (fun i _ => blockApprox x z h i)) (localBound x z h k)
  have p := compareTV k (blocks h x) (sample h z)
  have q := subsample h k z
  have u : 0≤dist (h*k) x z := nonneg _ _ (fun _ _ => nn _)
  unfold toll at *
  omega

theorem localResidual (x z : Seq) (hp : 0<h) (j : Nat) :
    blocks h (fun i => mag (rem h x (hold h (blocks h x)) i)) j ≤
    2*((h:Int)*localCost h x z j) := by
  let f := shift x (h*j)
  let a := z (h*j)
  let e := mag (blocks h x j-sample h z j)
  let g := fun i => (h:Int)*mag (f i-a)+e
  have p : blocks h (fun i => mag (rem h x (hold h (blocks h x)) i)) j ≤ total h g := by
    apply mono
    intro i hi
    have b := tri ((h:Int)*f i) ((h:Int)*a) (blocks h x j)
    rw [←Int.mul_sub,magMul,show mag (h:Int)=h by unfold mag; split <;> omega] at b
    have c : mag ((h:Int)*a-blocks h x j)=e := by
      change mag ((h:Int)*a-blocks h x j)=mag (blocks h x j-(h:Int)*a)
      unfold mag; split <;> split <;> omega
    rw [c] at b
    simp only [shift,rem,hold,Nat.mul_add_div hp,Nat.div_eq_of_lt hi,Nat.add_zero]
    exact b
  have d : e≤localCost h x z j := blockApprox x z h j
  have b := Int.mul_le_mul_of_nonneg_left d (show (0:Int)≤h by omega)
  unfold g at p
  rw [Carrier.add,left,Carrier.flat] at p
  change _ ≤ (h:Int)*localCost h x z j + (h:Int)*e at p
  omega

theorem residual (x z : Seq) (hp : 0<h) (k : Nat) :
    Bounded.mass (h*k) (rem h x (hold h (blocks h x))) ≤
    2*((h:Int)*toll h k x z) := by
  unfold Bounded.mass
  rw [chunks]
  have l := localBound x z h k
  have p := Int.mul_le_mul_of_nonneg_left l (show (0:Int)≤h by omega)
  apply Int.le_trans _ (Int.mul_le_mul_of_nonneg_left p (by decide : (0:Int)≤2))
  rw [←left,←left]
  exact mono _ _ _ (fun j _ => localResidual x z hp j)

#print axioms compressedTV
#print axioms residual
end GridSearch
