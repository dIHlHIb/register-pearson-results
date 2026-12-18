import MotifCombine
import Motif10
import Motif36
namespace TripleSearch.Frame
open BlockError Coherent CorrelationKernel
open Ledger MarginRaw PatternBound Trace
open Universal


variable {d : List Motif} {P Z D p q t : Int} {g e : Data}

theorem selectPhase (cert : valid d D P Z)
    (pos : 0<t) (a : 0≤p) (b : 0≤q)
    (l : ∀ r∈d, ∀ i, i<r.bits.length → 0≤e r i)
    (s : allPhases d g=D) (u : allPhases d e=D)
    (strict : P*(q*D+p*Z)<t*(D*D)) :
    ∃ r∈d, ∃ i, i<r.bits.length ∧
      r.bill*(q*e r i+p*(r.ceiling*r.ceiling))<t*(g r i*g r i) := by
  apply Classical.byContradiction
  intro no
  have h : ∀ v∈d.map (fun r => quoteAll r p q g e), priced t v := by
    intro v m
    obtain ⟨r,j,rfl⟩ := List.mem_map.mp m
    have c := cert.1 r j
    have y := Int.mul_nonneg a (RampEnergy.sqn r.ceiling)
    have g0 (i : Nat) (k : i<r.bits.length) :
        priced t ⟨g r i,r.bill,q*e r i+p*(r.ceiling*r.ceiling)⟩ :=
      ⟨Int.le_of_lt c.2.2.2.1,Int.add_nonneg (Int.mul_nonneg b (l r j i k)) y,
        Int.le_of_not_gt (fun v => no ⟨r,j,i,k,v⟩)⟩
    have w := pricePhases (r:=r) pos _ _ _ _ _ g0
    unfold quoteAll
    rw [Int.mul_assoc r.weight (r.bits.length:Int)]
    exact timesPrice _ _ _ _ (Int.le_of_lt c.1) w
  have v := sumPrices pos _ h
  rw [quoted,s,u,cert.2.2.2.1,cert.2.2.2.2] at v
  exact Int.not_le_of_gt strict v.2.2

/-- A rational certificate for the leading coefficient and the quadratic
    penalty in the information bound. -/
theorem longConstants : 0<mass36 ∧ 2000*leading36 < 1865*mass36 ∧
    constant36 < 702*mass36 := by decide

theorem shortConstants : 0<mass10 ∧ 1000*leading10 < 1062*mass10 ∧
    constant10 < 44*mass10 := by decide


#print axioms selectPhase
#print axioms longConstants
#print axioms shortConstants
end TripleSearch.Frame
