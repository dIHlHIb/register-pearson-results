import ProductBound
import OneBit
import OneNecessary
import ShiftNecessary
import ExactCoarse

/-! Tight deterministic bit losses. The restricted encoders in the
lower bounds are tested with arbitrary wraparound and arbitrary decoders. -/
namespace Sharp
open Counting Register RegisterLower

theorem price (t n D M a b p : Nat) (h : Feasible t n D M)
    (line : ∀ j, j≤n → p ≤ a*(n/(j+1))+b*j) :
    t*p ≤ a*(M-1) + b*(2*D) := by
  obtain ⟨r,fit,total,cap⟩ := LossFrontier.certificate _ _ _ _ h
  have s := Counting.mono t _ _ (fun i hi => line (r i) (fit i hi))
  rw [Counting.const,Counting.add,scale,scale] at s
  exact Nat.le_trans s (Nat.add_le_add (Nat.mul_le_mul_left a cap)
    (Nat.mul_le_mul_left b total))

/-- A supporting line at one point certifies a whole family of exact optima. -/
theorem family (t n D g a b : Nat) (gp : 0<g) (ap : 0<a)
    (radius : 2*D=t*(g-1))
    (line : ∀ j, j≤n → a*(n/g)+b*(g-1) ≤ a*(n/(j+1))+b*j) :
    Optimal t n D (t*(n/g)+1) := by
  have can := DetUpper.floor_protocol t n D t g (by omega) gp (by simp [radius])
  refine ⟨implements ⟨by omega,_,_,can⟩,?_⟩
  intro k h
  have z := price _ _ _ _ a b _ h line
  rw [radius,Nat.mul_add,Nat.mul_left_comm t a,Nat.mul_left_comm t b] at z
  have le := Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_right z) ap
  have := nonempty h
  omega

private def triple (x y z : Nat) : Inputs := fun i => if i=0 then x else if i=1 then y else z

private theorem witness (a g M : Nat) (d : Nat → Nat)
    (ok : DetUpper.Works 3 3 1 M (DetUpper.code a g) d)
    (x y z : Nat) (hx : x≤3) (hy : y≤3) (hz : z≤3)
    (hi : 2<x+y+z) (hit : (DetUpper.code a g 0 x+DetUpper.code a g 1 y+
      DetUpper.code a g 2 z)%M=0) : False := by
  have f : Fits 3 3 (triple x y z) := by
    intro i _
    unfold triple
    split <;> first | assumption | split <;> assumption
  have lo := (ok _ f).1
  have up := (ok (fun _ => 0) (by decide +revert)).2
  simp [count,DetUpper.code] at up
  simp only [count,Nat.zero_add,triple,ite_true,show (1:Nat)≠0 by decide,
    show (2:Nat)≠0 by decide,show (2:Nat)≠1 by decide,ite_false,hit] at lo
  omega

theorem anyDecoder (a g M : Nat) (ha : a≤3) (hg : 0<g) (hp : 0<M) (d : Nat → Nat)
    (ok : DetUpper.Works 3 3 1 M (DetUpper.code a g) d) : 10 ≤ M := by
  by_cases inactive : a<3
  · exact False.elim (witness a g M d ok 0 0 3 (by decide) (by decide)
      (by decide) (by decide) (by simp [DetUpper.code,show ¬ 2<a by omega]))
  have a3 : a=3 := by omega
  subst a
  by_cases notOne : 1<g
  · exact False.elim (witness 3 g M d ok 1 1 1 (by decide) (by decide)
      (by decide) (by decide) (by simp [DetUpper.code,Nat.div_eq_of_lt notOne]))
  have g1 : g=1 := by omega
  subst g
  have feas : Feasible 3 3 1 M := implements ⟨hp,_,_,ok⟩
  have m := OneBit.tiny 3 3 1 M feas (by decide) (by decide)
  by_cases large : 10≤M
  · exact large
  let x := min 3 M
  let y := min 3 (M-x)
  let z := M-x-y
  have bounds : x≤3 ∧ y≤3 ∧ z≤3 ∧ x+y+z=M ∧ 2<x+y+z := by unfold z y x; omega
  obtain ⟨hx,hy,hz,eq,hi⟩ := bounds
  exact False.elim (witness 3 1 M d ok x y z hx hy hz hi (by simp [DetUpper.code,eq]))

/-- The two witnesses force exactly one and two extra bits respectively. -/
theorem tight :
    (Feasible 3 3 1 (2^3) ∧ (∀ M, Feasible 3 3 1 M → 2^2 < M) ∧
      ∀ a g M, a≤3 → 0<g → 0<M → ∀ d,
      DetUpper.Works 3 3 1 M (DetUpper.code a g) d → 2^3 < M) ∧
    (Optimal 3 13 9 (2^2) ∧ ∀ a r M, a≤3 → 0<M → ∀ d,
      DetUpper.Works 3 13 9 M (DetUpper.code a (2^r)) d → 2^3 < M) := by
  refine ⟨⟨OneNecessary.feasible,?_,?_⟩,⟨ShiftNecessary.optimal,?_⟩⟩
  · intro M h
    have := OneBit.tiny 3 3 1 M h (by decide) (by decide)
    omega
  · intro a g M ha hg hp d ok
    exact Nat.lt_of_lt_of_le (by decide) (anyDecoder _ _ _ ha hg hp d ok)
  · intro a r M ha hp d ok
    exact Nat.lt_of_lt_of_le (by decide) (ShiftNecessary.arbitrary_decoder _ _ _ ha hp d ok)

#print axioms price
#print axioms family
#print axioms anyDecoder
#print axioms tight
end Sharp

