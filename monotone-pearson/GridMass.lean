import GridClip
import BinaryYoung
import BoxCertificate

namespace GridSearch
open Coherent CorrelationKernel MarginRaw BlockError Carrier PieceSigns PatternBound PatternBound.Bounded
variable {x y u v a b : Seq} {n i j k w h t e : Nat}

def errorMass (h k : Nat) (x : Seq) :=
  Bounded.mass (h*k) (rem h x (hold h (blocks h x)))

theorem nonnegativeTV (x : Seq) (n : Nat) : 0≤lengthTV x n :=
  Int.add_nonneg (Int.add_nonneg (nn _) (nonneg _ _ (fun _ _ => nn _))) (nn _)

theorem rootBound {s : Nat} {C D : Int} (x : Seq) (hp : 0<h) (sp : 0<s)
    (p : Parts x (h*k+1) s) (c : 0≤C) (dp : 0<D)
    (charge : ∀ B, 0≤B → C≤D*toll h k x (clip B x)) :
    C*C ≤ 16*(D*D)*((h:Int)*s*total (h*k) (sq x)) := by
  let A := D*((h:Int)*(s:Int)*4)
  let Y := D*total (h*k) (sq x)
  have ap : 0<A := Int.mul_pos dp (Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by decide))
  rw [show 16*(D*D)*((h:Int)*s*total (h*k) (sq x))=4*(A*Y) by
    unfold A Y; rw [show (16:Int)=4*4 by decide]; ac_rfl]
  apply optimize ap c
  intro B pos
  refine ⟨D*dist (h*k) x (clip B x),?_,?_⟩
  · apply Int.le_trans (charge _ pos)
    unfold toll
    rw [Int.mul_add]
    apply Int.add_le_add (Int.le_refl _)
    apply Int.le_trans (Int.mul_le_mul_of_nonneg_left
      (Int.mul_le_mul_of_nonneg_left (clipTV pos p) (show (0:Int)≤h by omega))
      (Int.le_of_lt dp))
    unfold A
    apply (fun {u v : Int} (a : u=v) => (show u≤v by rw [a]; exact Int.le_refl _)); ac_rfl
  rw [Int.mul_left_comm]
  exact Int.mul_le_mul_of_nonneg_left (tailCost pos _ _) (Int.le_of_lt dp)

theorem prices {s : Nat} (x : Seq) (hp : 0<h) (sp : 0<s) (p : Parts x (h*k+1) s)
    (tail : blocks h x k=0) (stop : x (h*k)=0) :
    let Y := (h:Int)*s*total (h*k) (sq x)
    errorMass h k x*errorMass h k x ≤ 64*((h:Int)*h)*Y ∧
    lengthTV (blocks h x) k*lengthTV (blocks h x) k ≤ 144*Y := by
  intro Y
  constructor
  · have r := rootBound (k:=k) (C:=errorMass h k x) (D:=2*(h:Int)) x hp sp p
      (nonneg _ _ (fun _ _ => nn _)) (by omega) (fun B _ => by
        rw [Int.mul_assoc]
        exact residual x (clip B x) hp k)
    apply Int.le_trans r
    apply (fun {u v : Int} (a : u=v) => (show u≤v by rw [a]; exact Int.le_refl _))
    unfold Y
    rw [show (64:Int)=16*(2*2) by decide]; ac_rfl
  have w := rootBound (k:=k) (C:=lengthTV (blocks h x) k) (D:=3) x hp sp p
    (nonnegativeTV _ _) (by decide) (fun B pos => by
      apply compressedTV x (clip B x) h k tail
      simp only [clip,stop,Int.max_def,Int.min_def]
      split <;> split <;> omega)
  simpa using w

theorem textMass (x : Seq) (hp : 0<h) (k : Nat) :
    errorMass h k x ≤ 2*((h:Int)*((h:Int)*lengthTV x (h*k))) := by
  have a := residual x x hp k
  have b : dist (h*k) x x=0 := by
    apply emptySum; intro i _; simp [mag]
  rwa [toll,b,Int.zero_add] at a

#print axioms rootBound
#print axioms prices
#print axioms textMass
end GridSearch
