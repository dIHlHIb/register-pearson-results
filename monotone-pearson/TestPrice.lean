import TestPeriod
namespace TripleSearch.Frame
open BlockError Coherent CorrelationKernel
open Ledger MarginRaw PatternBound Trace
open Universal


namespace TestPeriod

/-- Dual signs for the two simple periodic tests. Scores scaled by 8. -/
def A (m : Nat) (a b c d : Int) :=
  let r := fun i => (formula i (m/3) (m%3)).1
  6*a*(m%2:Int)+b*r 0+c*r 1+d*r 2

def B (m : Nat) (a b c d : Int) :=
  let r := fun i => (formula i (m/3) (m%3)).2
  (if m%2=0 then 6*a*m else 0)+b*r 0+c*r 1+d*r 2

def accepted (m : Nat) (a b c d : Int) :=
  let u := A m a b c d
  let v := B m a b c d
  let M := (m:Int)
  decide (1000000*(u*u*(M*M-1)+3*(v*v))≤783^2*64*M*(M*M-1))

def short := (List.range 5).all fun i =>
  [1,-1].all fun a => [1,-1].all fun b => [1,-1].all fun c =>
    [1,-1].all fun d => accepted (3+i) a b c d

theorem smallPass : short=true := by decide +kernel

theorem slopeMass (m : Nat) (p : 3≤m) :
    3*(mag (formula 0 (m/3) (m%3)).2+mag (formula 1 (m/3) (m%3)).2+
       mag (formula 2 (m/3) (m%3)).2)≤8*m := by
  have e : m%3=0 ∨ m%3=1 ∨ m%3=2 := by omega
  rcases e with a|a|a <;> simp [formula,a,mag] <;> repeat' split <;> omega

theorem longCase (m : Int) (h : 8≤m) :
    8*m ≤ m*m ∧ 63*m ≤ 8*(m*m-1) ∧
    (1000000:Int)*(144*63+3*13^2*64)<783^2*8*144*63 := by
  have := Int.mul_le_mul_of_nonneg_right h (by omega : 0≤m)
  exact ⟨this,by omega,by decide⟩

theorem diffuse :
    (3*60^2+10000:Int)*1000 ≤ 972*400*60 ∧
    (3*94^2+10000:Int)*1000 ≤ 972*400*94 ∧
    (940*817:Int)<1000*972 ∧
    (1000^2-940^2:Int)*(1000^2-817^2)<(1000*972-940*817)^2 ∧
    2*(972:Int)^2<3*796^2 ∧ 2*(1000:Int)^2<3*817^2 ∧
    22*(797:Int)^2<14*1000^2 := by decide

end TestPeriod

#print axioms TestPeriod.smallPass
#print axioms TestPeriod.slopeMass
#print axioms TestPeriod.longCase
#print axioms TestPeriod.diffuse
end TripleSearch.Frame
