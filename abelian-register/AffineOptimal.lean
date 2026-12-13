import AffineLift
import AffineLocal
import Balanced

/-! Complete characterization for arbitrary cyclic encoders and
a nonnegative integer affine decoder when 6D < tn. -/
namespace AffineOptimal
open Counting DetUpper

theorem certificate (t n D M g b : Nat) (hp : 0<M) (big : 6*D<t*n)
    (enc : Nat → Nat → Nat) (ok : Works t n D M enc (fun y => g*y+b)) :
    0<g ∧ ∃ c e : Nat → Nat, count t c<M ∧ count t e≤2*D ∧
      ∀ i, i<t → g-1≤e i ∧ n≤g*c i+e i := by
  obtain ⟨wide,f,k,lift⟩ := AffineLift.lift _ _ _ _ _ _ hp big enc ok
  have hg : 0<g := by
    cases g with
    | zero => simp at wide
    | succ _ => omega
  obtain ⟨lo,h1⟩ := Classical.axiomOfChoice (fun i => AffineLocal.localBound n g hg (f i))
  obtain ⟨hi,h2⟩ := Classical.axiomOfChoice h1
  obtain ⟨u,h3⟩ := Classical.axiomOfChoice h2
  obtain ⟨v,h4⟩ := Classical.axiomOfChoice h3
  obtain ⟨c,h5⟩ := Classical.axiomOfChoice h4
  obtain ⟨e,h6⟩ := Classical.axiomOfChoice h5
  have spec (i : Nat) : lo i≤n ∧ hi i≤n ∧ u i≤n ∧ v i≤n ∧
      f i (hi i)=f i (lo i)+c i ∧ u i+g*f i (v i)=v i+g*f i (u i)+e i ∧
      min n (g-1)≤e i ∧ n≤g*c i+e i := h6 i
  have hlo := lift lo (fun i _ => (spec i).1)
  have hhi := lift hi (fun i _ => (spec i).2.1)
  have sum := congrArg (count t) (funext (fun i => (spec i).2.2.2.2.1))
  rw [add] at sum
  have bound := Nat.mod_lt (count t (fun i => enc i (hi i))) hp
  have fits : count t c<M := by omega
  have residual := congrArg (count t) (funext (fun i => (spec i).2.2.2.2.2.1))
  rw [add,scale,add,add,scale] at residual
  have fu : ∀ i, i<t → u i≤n := fun i _ => (spec i).2.2.1
  have fv : ∀ i, i<t → v i≤n := fun i _ => (spec i).2.2.2.1
  have hu := congrArg (fun z => g*z) (lift u fu)
  have hv := congrArg (fun z => g*z) (lift v fv)
  simp only [Nat.mul_add] at hu hv
  have su := (ok u fu).1
  have sv := (ok v fv).2
  simp only at su sv
  have total : count t e≤2*D := by omega
  have above := mono t (fun _ => min n (g-1)) e (fun i _ => (spec i).2.2.2.2.2.2.1)
  rw [const] at above
  have good : g-1≤n := by
    by_cases h : n≤g-1
    · rw [Nat.min_eq_left h] at above
      omega
    · omega
  refine ⟨hg,c,e,fits,total,?_⟩
  intro i _
  have p := (spec i).2.2.2.2.2.2
  rwa [Nat.min_eq_right good] at p

/-- At any fixed positive gain g, adjacent clipping levels suffice
against unrestricted position-dependent cyclic encoders. -/
theorem exact (t n D M g : Nat) (hp : 0<M) (big : 6*D<t*n) :
    (∃ enc b, Works t n D M enc (fun y => g*y+b)) ↔
      0<g ∧ Balanced.cost t n g M ≤ 2*D := by
  have ht : 0<t := by
    cases t with
    | zero => simp at big
    | succ _ => omega
  constructor
  · rintro ⟨enc,b,ok⟩
    obtain ⟨gp,c,e,fit,pay,each⟩ := certificate _ _ _ _ _ _ hp big enc ok
    exact ⟨gp,Nat.le_trans (Balanced.minimum t n g M ht c e fit each) pay⟩
  · rintro ⟨gp,paid⟩
    exact ⟨_,_,Balanced.construct t n g D M ht hp gp paid⟩

theorem chip (M D g b : Nat) (hp : 0<M) (cap : M≤2048)
    (enc : Nat → Nat → Nat) (ok : Works 256 255 D M enc (fun y => g*y+b)) :
    3596 ≤ D := by
  by_cases simple : 3596≤D
  · exact simple
  obtain ⟨gp,c,e,fit,pay,each⟩ := certificate _ _ _ _ _ _ hp (by omega) enc ok
  have floorPrice := mono 256 (fun _ => g-1) e (fun i hi => (each i hi).1)
  rw [const] at floorPrice
  have below := mono 256 (fun _ => 255) (fun i => g*c i+e i) (fun i hi => (each i hi).2)
  rw [const,add,scale] at below
  by_cases lo : g≤28
  · have := Nat.mul_le_mul_right (count 256 c) lo
    omega
  have eq : g=29 := by omega
  subst g
  have sharp := mono 256 (fun _ => 220) (fun i => 24*c i+e i) (by
    intro i hi
    have := each i hi
    change 220≤24*c i+e i
    by_cases h : c i≤7 <;> omega)
  rw [const,add,scale] at sharp
  omega

theorem chip4096 (M g b : Nat) (hp : 0<M) (enc : Nat → Nat → Nat)
    (ok : Works 256 255 4096 M enc (fun y => g*y+b)) :
    1785 ≤ M := by
  obtain ⟨gp,c,e,fit,pay,each⟩ := certificate _ _ _ _ _ _ hp (by decide) enc ok
  have floorPrice := mono 256 (fun _ => g-1) e (fun i hi => (each i hi).1)
  rw [const] at floorPrice
  have below := mono 256 (fun _ => 255) (fun i => g*c i+e i) (fun i hi => (each i hi).2)
  rw [const,add,scale] at below
  by_cases lo : g≤32
  · have := Nat.mul_le_mul_right (count 256 c) lo
    omega
  have eq : g=33 := by omega
  subst g
  have sharp := mono 256 (fun _ => 39) (fun i => c i+e i) (by
    intro i hi; have := each i hi; change 39≤c i+e i; omega)
  rw [const,add] at sharp
  omega

#print axioms certificate
#print axioms exact
#print axioms chip
#print axioms chip4096
end AffineOptimal
