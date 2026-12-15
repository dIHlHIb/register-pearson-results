import PeakDecode
namespace TripleSearch

namespace Trains.Pack
open Ledger Coherent BlockError CorrelationKernel PatternBound PatternBound.Bounded MarginRaw

theorem boundSlide (n d : Nat) (f g : Seq) (h : ∀ i, f i=1 ∨ f i= -1) :
    mag (slide n d f g)≤total n (sq g) ∧ mag (slide n d g f)≤total n (sq g) := by
  constructor
  · by_cases nd : d≤n
    · unfold slide
      rw [truncate (n-d) n _ (by omega)
        (by intro j h _; simp [show ¬j+d<n by omega])]
      refine Int.le_trans (magSum _ _) (Int.le_trans ?_ (portion (i:=d) (n:=n-d) g (by omega)))
      apply mono
      intro i hi
      dsimp only
      rw [if_pos (by omega : i+d<n),magMul]
      have a : mag (f i)=1 := by rcases h i with e|e <;> simp [e,mag]
      rw [a,Int.one_mul,Nat.add_comm]
      exact magSq _
    rw [shiftedOut n _ _ _ (by omega),show mag 0=0 by decide]
    exact energyPos _ _
  · refine Int.le_trans (magSum _ _) ?_
    apply mono
    intro i _
    dsimp only
    by_cases lt : i+d<n
    · rw [if_pos lt,magMul]
      have a : mag (f (i+d))=1 := by rcases h (i+d) with e|e <;> simp [e,mag]
      rw [a,Int.mul_one]
      exact magSq _
    rw [if_neg lt,show mag 0=0 by decide]
    exact RampEnergy.sqn _

theorem boundAll (vs : List Tile) (d : Nat) : mag (traceScore vs d)≤2*E vs := by
  induction vs with
  | nil => simp [traceScore,E,mag]
  | cons v vs ih =>
    obtain ⟨l,r⟩ := boundSlide v.span d v.sign v.wave (by
      intro i;unfold Tile.sign;split <;> simp)
    have z : mag (slide v.span d v.sign v.wave+slide v.span d v.wave v.sign)
        ≤2*total v.span (sq v.wave) := by
      unfold mag at *
      split <;> omega
    have t := Int.mul_le_mul_of_nonneg_left z (show (0:Int)≤v.count by omega)
    rw [Int.mul_left_comm _ 2] at t
    have u : mag (v.out d) ≤ 2*(v.count*total v.span (sq v.wave)) := by
      rw [Tile.out,magMul,show mag (v.count:Int)=v.count by unfold mag;split <;>omega]
      exact t
    rw [traceScore,E]
    unfold sq at u
    unfold mag at ih u ⊢
    split <;> omega

theorem certificate (b : Int) (p : Nat) (vs : List Tile)
    (ok : vs.all (admissible (p+1))=true) (big : 2*E vs<b) (pos : 0<b)
    (residue : packed b p vs % b^p=0)
    (d : Nat) (hd : 0<d) : traceScore vs d=0 := by
  by_cases h : p+1≤d
  · exact flatTail _ _ _ ok h
  have step := packedMod b p vs ok
  have u := Int.dvd_sub (Int.dvd_of_emod_eq_zero residue) step
  rw [Int.sub_sub_self] at u
  refine decode b p (traceScore vs) pos ?_ u d hd (by omega)
  intro i
  have v := boundAll vs i
  unfold mag at v
  omega

#print axioms boundSlide
#print axioms boundAll
#print axioms certificate
end Trains.Pack
end TripleSearch
