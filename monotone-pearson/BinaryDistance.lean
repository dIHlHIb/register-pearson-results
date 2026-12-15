import BinaryClipped
namespace BinaryPearson
open Coherent CorrelationKernel MarginRaw BlockError Carrier PieceSigns PatternBound PatternBound.Bounded
variable {r s W g J a m q i j n k P L d T b : Nat} {U A B : Int} {x y : Seq}

open GridSearch
variable {z e : Seq} {H : Int}

theorem distanceTwo (pos : 0≤H) (p : Parts y W s) (b : bits (W+1) x)
    (h : localData H z (twoStep x) y e W) :
    4*H*mag (value W (twoStep x) y) ≤
      96*((s:Int)*(H*H)) + 64*(H*H) + 3*total W (sq e) := by
  let w := twoStep x
  let c := clip (2*H) y
  let g := fun i => w i*(y i-c i)
  have t : value W w y=value W w c+total W g := by
    unfold value
    rw [←Carrier.add]
    apply congrSum
    intro i _
    dsimp only [g]; rw [Int.mul_sub]; omega
  have a := clippedTwo pos p b
  have t1 : mag (value W w y) ≤ 8*(H*(s:Int))+Bounded.mass W g := by
    rw [t]
    have q := magSum W g
    change mag (value W w c) ≤ _ at a
    unfold mag at a q ⊢
    split at a <;> split at q <;> split <;> omega
  have t2 := Int.mul_le_mul_of_nonneg_left t1 (show 0≤4*H by omega)
  rw [Int.mul_add,show 4*H*(8*(H*(s:Int)))=32*((s:Int)*(H*H)) by
    change _ = 4*8*((s:Int)*(H*H)); ac_rfl] at t2
  have t3 : 4*H*Bounded.mass W g ≤ 64*total W (marked H z w)+total W (sq e) := by
    unfold Bounded.mass
    rw [←left,←left W (marked H z w),←Carrier.add]
    apply mono
    intro i hi
    apply residue pos (h.1 i hi)
    have l := b i (by omega)
    have r := b (i+2) (by omega)
    unfold w twoStep; omega
  have u := markTotal pos p h
  have m := (markedBound H z w 0).2
  change 96*total W (marked H z w) ≤ 96*(marked H z w 0+_) +_ at u
  change 4*H*mag (value W w y) ≤ _
  omega

theorem conflict (large : 32≤s) (pos : 0<H) (p : Parts y W s) (b : bits (W+1) x)
    (a : Nat) (ha : a=0 ∨ a=1)
    (sel : ∀ i, i<W → z i=0 ∨ z i=jumpAt x (i+a))
    (fit : ∀ i, i<W → charge H z y e i)
    (energy : total W (sq e) ≤ 8*((s:Int)*(H*H))+5*(H*H))
    (gap : 126*((s:Int)*(H*H))-96*(H*H) ≤ 4*H*mag (value W (twoStep x) y)) :
    False := by
  have adj : localData H z (twoStep x) y e W :=
    ⟨fit,fun _ l => binaryNeighbors b ha sel (twoStep x) (fun _ _ => rfl) l⟩
  have u := distanceTwo (by omega) p b adj
  have hp := Int.mul_pos pos pos
  have sp := Int.mul_le_mul_of_nonneg_right (show (32:Int)≤(s:Int) by omega) (Int.le_of_lt hp)
  omega

#print axioms distanceTwo
#print axioms conflict
/-- A certificate is needed only when two starts at distance two disagree.
The selected adjacent edge can be either the first or the second. -/
def tripleCertificate (s W : Nat) (x : Seq) : Prop :=
  ∃ (a : Nat) (H : Int) (z e y : Seq),
    0<H ∧ Parts y W s ∧ (a=0 ∨ a=1) ∧
    (∀ i, i<W → z i=0 ∨ z i=jumpAt x (i+a)) ∧
    (∀ i, i<W → charge H z y e i) ∧
    total W (sq e) ≤ 8*((s:Int)*(H*H))+5*(H*H) ∧
    126*((s:Int)*(H*H))-96*(H*H) ≤ 4*H*mag (value W (twoStep x) y)

theorem twoProbes (large : 32≤s) (b : bits (W+n) x)
    (hits : Nat → Bool)
    (h : ∀ i, i+2≤n → hits i ≠ hits (i+2) → tripleCertificate s W (shift x i)) :
    ∀ i, i≤n → hits i=hits (i%2) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    by_cases l : i<2
    · rw [Nat.mod_eq_of_lt l]
    obtain ⟨j,rfl⟩ : ∃ j, i=j+2 := ⟨i-2,by omega⟩
    have u : hits j=hits (j+2) := by
      by_cases f : hits j=hits (j+2)
      · exact f
      obtain ⟨a,H,z,e,y,hp,p,ha,sel,fit,en,gap⟩ := h j hi f
      exact (conflict large hp p (x:=shift x j)
        (fun i l => b (j+i) (by omega)) a ha sel fit en gap).elim
    rw [←u,show (j+2)%2=j%2 by omega]
    exact ih j (by omega) (by omega)

#print axioms twoProbes
end BinaryPearson
