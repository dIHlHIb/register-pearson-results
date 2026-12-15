import BulkNine
namespace TripleSearch

namespace Ledger

/-- A deterministic decision-only strategy. A node can choose its next
index from all preceding answers. -/
inductive Strategy where
  | done : Nat → Strategy
  | ask : Fin 9 → Strategy → Strategy → Strategy

def run : Strategy → Nat → Nat
  | .done a,_ => a
  | .ask i l r,w => if w.testBit i.val then run r w else run l w

def depth : Strategy → Nat
  | .done _ => 0
  | .ask _ l r => 1+max (depth l) (depth r)

def charge : Strategy → Nat → Nat
  | .done _,_ => 0
  | .ask i l _,w => (w.testBit i.val).toNat + charge l w

theorem detect (s : Strategy) (w : Nat) (diff : run s w≠run s 0) : 1≤charge s w := by
  induction s with
  | done x => exact False.elim (diff rfl)
  | ask i l r ih _ =>
    rw [charge]
    cases h : w.testBit i.val with
    | true => simp
    | false =>
      have q : run l w≠run l 0 := by simpa [run,h] using diff
      simpa using ih q

theorem disjoint : ∀ i : Fin 9,
    ((1:Nat).testBit i.val).toNat + ((256:Nat).testBit i.val).toNat +
    ((34:Nat).testBit i.val).toNat + ((68:Nat).testBit i.val).toNat +
    ((136:Nat).testBit i.val).toNat ≤ 1 := by decide

theorem spending (s : Strategy) :
    charge s 1+charge s 256+charge s 34+charge s 68+charge s 136≤depth s := by
  induction s with
  | done => simp [charge,depth]
  | ask i l r ih _ =>
    simp only [charge,depth]
    have := disjoint i
    omega

def solves (s : Strategy) :=
  ∀ w : Nat, w<512 → Realizes (text common) w → run s w=w

/-- In particular the lower bound holds even with the common binary
text fixed and known. The only oracle access to the unknown template
is through Boolean answers at indices between zero and eight. -/
theorem fiveNecessary (s : Strategy) (ok : solves s) : 5≤depth s := by
  have z := ok 0 (by decide) family0.2
  have a := detect s 1 (by rw [z,ok 1 (by decide) family1.2]; decide)
  have b := detect s 256 (by rw [z,ok 256 (by decide) family256.2]; decide)
  have c := detect s 34 (by rw [z,ok 34 (by decide) family34.2]; decide)
  have d := detect s 68 (by rw [z,ok 68 (by decide) family68.2]; decide)
  have e := detect s 136 (by rw [z,ok 136 (by decide) family136.2]; decide)
  have := spending s
  omega

theorem guard :
    5*W>(6*budget+4)*G*G ∧ 0<variance ∧
    4*variance=(W:Int)*W := by decide +kernel

#print axioms detect
#print axioms disjoint
#print axioms spending
#print axioms fiveNecessary
#print axioms guard
end Ledger
end TripleSearch
