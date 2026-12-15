import SharpCell
namespace TripleSearch.Lag
open BlockError Coherent CorrelationKernel MarginRaw PatternBound Trace

open Ledger

theorem repeated (h k i : Nat) (hp : 0<h) (hi : i≤h) (y : Seq) :
    product (bits h) (loop (3*h) y) (k*(3*h)) i=(k:Int)*total (2*h) (shift y (h-i)) := by
  rw [←onCell _ _ hp hi,product,product,←loopSum _ _ _ (by omega)]
  apply congrSum;intro j _
  simp [loop,bits,Nat.add_mod]

theorem realize (h k : Nat) (hp : 0<h) :
    let n := k*(3*h)
    binary (bits h) ∧ AP (wave h) n k ∧ total n (wave h)=0 ∧
    total n (sq (wave h))=(k:Int)*(h*denom h) ∧
    ∀ i, i≤h → total n (shift (bits h) i)=k*(2*(h:Int)) ∧
      product (bits h) (wave h) n i=k*(2*(h:Int)*(h-2*i)) := by
  have r : AP (ramp h) (3*h) 1 := .atom (1-3*(h:Int)) 2 (by intros;rfl)
  have m := loopAP k r (by omega)
  rw [Nat.mul_one] at m
  obtain ⟨a,b⟩ := massCell h
  refine ⟨bitsBinary h,m,?_,?_,?_⟩
  · rw [wave,loopSum _ _ _ (by omega),a,Int.mul_zero]
  · rw [wave,show sq (loop (3*h) (ramp h))=loop (3*h) (sq (ramp h)) from rfl,
      loopSum _ _ _ (by omega),b]
  intro i hi
  constructor
  · have v := repeated h k i hp hi (fun _ => 1)
    simp only [product,loop,Int.one_mul,shift,Carrier.flat,Int.mul_one] at v
    rw [show shift (fun _ => (1:Int)) (h-i)=(fun _ => (1:Int)) by rfl,Carrier.flat,Int.mul_one,Int.natCast_mul,show ((2:Nat):Int)=2 by rfl] at v
    exact v
  rw [wave,repeated _ _ _ hp hi,←onCell _ _ hp hi,signal _ _ hp hi]

/-- The same input attains the universal endpoint bound and all interior
raw products form an arithmetic progression. -/
theorem equality (h k : Nat) (hp : 0<h) (kp : 0<k) :
    let n := k*(3*h)
    let F := product (bits h) (wave h) n
    0<total n (sq (wave h)) ∧
    (9*((h:Int)*h)-1)*((F h-F 0)*(F h-F 0))=
      (k:Int)*(16*h*h*h*total n (sq (wave h))) := by
  obtain ⟨_,_,_,e,v⟩ := realize h k hp
  have g := (v h (by omega)).2
  have a := (v 0 (by omega)).2
  dsimp only
  rw [e,g,a,show (h:Int)-2*h= -(h:Int) by omega,Int.natCast_zero,Int.mul_zero,
    Int.sub_zero,Int.mul_neg,Int.mul_neg]
  refine ⟨Int.mul_pos (by omega) (Int.mul_pos (by omega) (positive h (by omega)).1),?_⟩
  rw [show -(k*(2*(h:Int)*h))-k*(2*h*h) = -(2*(k*(2*h*h))) by omega,
    Int.neg_mul_neg,show (16:Int)=2*2*2*2 by decide]
  unfold denom
  ac_rfl

#print axioms repeated
#print axioms realize
#print axioms equality
end TripleSearch.Lag
