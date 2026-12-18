import FrameSix
namespace TripleSearch.Frame
open BlockError Coherent CorrelationKernel
open Ledger MarginRaw PatternBound Trace
open Universal


/-- A branch whose squared gain per unit cost reaches the global price.
    Both the gains and prices may be rescaled to clear denominators. -/
theorem chooseLeg (g d : Seq) (pos : 0<total 6 d) :
    ∃ i, i<6 ∧ total 6 g*total 6 g*d i≤6*total 6 d*(g i*g i) := by
  have q := cs (fun _ => 1) g 6
  have c : total 6 g*total 6 g≤6*total 6 (sq g) := by
    simpa [Universal.inner,Universal.energy,sq,Carrier.flat] using q
  apply Classical.byContradiction
  intro no
  have h := mono 6 (fun i => 6*total 6 d*(g i*g i)+1)
    (fun i => total 6 g*total 6 g*d i) (by
      intro i l
      exact Int.add_one_le_of_lt (Int.lt_of_not_ge (fun a => no ⟨i,l,a⟩)))
  rw [Carrier.add,Carrier.flat,PatternBound.left,PatternBound.left] at h
  have p := Int.mul_le_mul_of_nonneg_right c (Int.le_of_lt pos)
  rw [show 6*total 6 (sq g)*total 6 d=6*total 6 d*total 6 (fun i => g i*g i) from
    by unfold sq;ac_rfl] at p
  omega

def charge (energySum : Seq) (cost scale : Int) : Seq :=
  fun i => scale*energySum i+cost*(cap i*cap i)

theorem pick (g e : Seq) (v t p q : Int) (gain : total 6 g=16*v)
    (bill : total 6 e=16*t) (pos : 0<q*(16*t)+72*p) :
    ∃ i, i<6 ∧ (16*v)*(16*v)*(q*e i+p*(cap i*cap i))≤
      6*(q*(16*t)+72*p)*(g i*g i) := by
  have h : total 6 (charge e p q)=q*(16*t)+72*p := by
    unfold charge
    rw [Carrier.add,PatternBound.left,PatternBound.left,bill,
      show total 6 (fun i => cap i*cap i)=72 by decide,Int.mul_comm p]
  have a := chooseLeg g (charge e p q) (by rw [h];exact pos)
  rw [h,gain] at a;exact a


#print axioms pick
end TripleSearch.Frame
