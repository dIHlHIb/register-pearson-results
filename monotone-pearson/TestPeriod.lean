import GameSeparation
namespace TripleSearch.Frame
open BlockError Coherent CorrelationKernel
open Ledger MarginRaw PatternBound Trace
open Universal


namespace TestPeriod

def digit (p : Nat) : Int := if p%3=0 then 1 else if p%3=1 then 0 else -1
def h (p m : Nat) := total m (fun i => digit (p+i))
def g (p m : Nat) := total m (fun i => (2:Int)*i*digit (p+i))
def line (p m : Nat) := g p m+(1-(m:Int))*h p m

theorem block (p k : Nat) :
    h p (3*k)=0 ∧ g p (3*k)=(k:Int)*(2*digit (p+1)+4*digit (p+2)) := by
  induction k with
  | zero => simp [h,g,total]
  | succ k ih =>
    have e (i : Nat) : digit (p+(3*k+i))=digit (p+i) := by
      unfold digit;rw [Nat.add_left_comm p, Nat.add_mod];simp [Nat.mod_mod]
    have r : digit p+digit (p+1)+digit (p+2)=0 := by
      unfold digit;repeat' split <;> try omega
    have a := congrArg (fun z => (2:Int)*(3*(k:Int))*z) r
    dsimp only at a
    rw [Nat.mul_succ]
    unfold h g at *
    simp only [total.eq_2,show digit (p+3*k)=digit p by simpa using e 0,e 1,e 2,ih.1,ih.2,
      Int.natCast_succ,Int.natCast_mul,show ((3:Nat):Int)=3 by rfl,Int.mul_add,Int.add_mul,
      Int.mul_one,Int.one_mul,Int.mul_zero] at *
    simp only [Int.mul_assoc,Int.mul_left_comm (k:Int) 3,Int.mul_left_comm (k:Int) 4] at a ⊢
    constructor <;> omega

def formula (p k j : Nat) : Int × Int :=
  if j=0 then (0,if p=0 then -4*(k:Int) else 2*k)
  else if j=1 then (digit p,if p=1 then 2*(k:Int) else -(k:Int))
  else (if p=0 then 1 else if p=1 then -1 else 0,
        if p=2 then 2*((k:Int)+1) else -((k:Int)+1))

theorem residues (p k j : Nat) (b : p<3) (c : j<3) :
    (h p (3*k+j),line p (3*k+j))=formula p k j := by
  obtain ⟨u,v⟩ := block p k
  have e : digit (p+3*k)=digit p := by unfold digit;rw [Nat.add_mod];simp
  have d : digit (p+(3*k+1))=digit (p+1) := by
    unfold digit;rw [Nat.add_left_comm p, Nat.add_mod];simp
  have a : p=0 ∨ p=1 ∨ p=2 := by omega
  have z : j=0 ∨ j=1 ∨ j=2 := by omega
  unfold line h g at *
  rcases a with rfl|rfl|rfl <;> rcases z with rfl|rfl|rfl <;>
    simp only [Nat.add_zero,total.eq_2,u,v,e,d] <;>
    simp [formula,digit,Int.mul_add,Int.add_mul] <;> omega

end TestPeriod

#print axioms TestPeriod.block
#print axioms TestPeriod.residues
end TripleSearch.Frame
