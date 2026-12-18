import WaveData
namespace TripleSearch.Frame
open BlockError Coherent CorrelationKernel
open Ledger MarginRaw PatternBound Trace
open Universal


namespace Wave

/-- Alternating series for arctan(1/n) at scale 10^18.
    Even terms counts truncate below the exact value. -/
def angle (n m : Int) :=
  ((List.range m.toNat).map fun (j : Nat) =>
    (-1:Int)^j*(10^18 / ((2*(j:Int)+1)*n^(2*j+1)))).sum

theorem machin :
    3141592653*10^9 < 16*(angle 5 14-14)-4*(angle 239 5+5) ∧
    16*(angle 5 15+15)-4*(angle 239 4-4)<3141592654*10^9 := by
  decide +kernel

theorem taylor : (16:Int)^18 * 10^9 < fac 18 * 10^18 := by decide

/-- The reciprocal square estimate on |x|≤1/10. -/
theorem reciprocal (x y : Int) (p : 0≤y) (h : -y≤10*x) :
    y^4 ≤ (y*y-2*x*y+4*x*x)*((y+x)*(y+x)) := by
  have a := Int.mul_le_mul_of_nonneg_right
    (show 0≤y+6*x by omega) p
  have c : 0≤y*y+6*x*y+4*x*x := by
    have z := RampEnergy.sqn x
    rw [Int.add_mul] at a
    rw [Int.mul_assoc 4];omega
  have w := Int.mul_nonneg (RampEnergy.sqn x) c
  simp only [Int.pow_succ,Int.pow_zero,Int.mul_one,Int.add_mul,Int.mul_add,Int.sub_mul,
    Int.mul_sub,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] at w ⊢
  simp only [Int.mul_comm y (6:Int),Int.mul_comm y (2:Int),Int.mul_comm y (4:Int),
    Int.mul_comm x (4:Int),Int.mul_left_comm x (2:Int),Int.mul_left_comm y (2:Int),
    Int.mul_left_comm x (4:Int),Int.mul_left_comm y (4:Int),
    Int.mul_left_comm x (6:Int),Int.mul_left_comm y (6:Int)] at w ⊢
  omega

abbrev certifiedGain (charge : Int) :=
  let h := 22*(M:Int)
  let d := 14*(K:Int)
  let a := 12*(P:Int)^2*49
  1333725*484*charge*100000*a*(180*d^4+50*h^2*d^2+h^4) <
    1000000*8*49*(K:Int)*R*99998*(a-484)*(180*d^4)

theorem gain : certifiedGain 61610593907 ∧ (4:Int)*1000000<3*1333725 := by
  decide +kernel

end Wave

#print axioms Wave.machin
#print axioms Wave.taylor
#print axioms Wave.reciprocal
#print axioms Wave.gain
end TripleSearch.Frame
