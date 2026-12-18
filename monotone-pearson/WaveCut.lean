import BlockMass
namespace TripleSearch.Frame
open BlockError Coherent CorrelationKernel
open Ledger MarginRaw PatternBound Trace
open Universal


namespace Wave

def profit (m s r : Int) :=
  s*s/m + if m=1 then 0 else 3*r*r/(m*(m*m-1))

/-- Cleared lower estimate on the projected squared energy of a line. -/
def below (m s r e : Int) :=
  if m=1 then e≤s*s else e*(m*(m*m-1)) ≤ s*s*(m*m-1)+3*r*r

theorem roundDown (m s r : Int) (h : 0<m) : below m s r (profit m s r) := by
  unfold below profit
  by_cases e : m=1
  · simp [e]
  have p : 0<m*m-1 := by
    have := Int.mul_le_mul_of_nonneg_right (by omega : 2≤m) (by omega : 0≤m)
    omega
  rw [if_neg e,if_neg e,Int.add_mul,←Int.mul_assoc]
  exact Int.add_le_add (Int.mul_le_mul_of_nonneg_right (Int.ediv_mul_le _ (by omega)) (by omega))
    (Int.ediv_mul_le _ (by have := Int.mul_pos h p;omega))

def mass (f : Seq) (i m : Nat) := total m (fun j => f (i+j))
def moment (f : Seq) (i m : Nat) :=
  total m (fun j => ((2:Int)*j+1-m)*f (i+j))

inductive Plan (f : Seq) : Nat → Nat → Nat → Int → Prop
  | nil (i : Nat) : Plan f i 0 0 0
  | add {i m n k : Nat} {a b : Int} :
      0<m → below m (mass f i m) (moment f i m) a →
      Plan f (i+m) n k b → Plan f i (m+n) (k+1) (a+b)

def score (f : Seq) (i : Nat) : List Nat → Int
  | [] => 0
  | m::l => profit m (mass f i m) (moment f i m)+score f (i+m) l

/-- The dynamic program may choose any partition. Recomputing its
    moments suffices for a certificate, with no optimality hypothesis. -/
theorem sound (f : Seq) (i : Nat) (l : List Nat) (p : ∀ m∈l, 0<m) :
    Plan f i l.sum l.length (score f i l) := by
  induction l generalizing i with
  | nil => exact Plan.nil i
  | cons m l ih =>
    have w := p m (by simp)
    exact Plan.add w (roundDown _ _ _ (by omega)) (ih _ (fun _ h => p _ (by simp [h])))

end Wave

#print axioms Wave.roundDown
#print axioms Wave.sound
end TripleSearch.Frame
