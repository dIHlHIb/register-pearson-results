import UniversalCommon
namespace TripleSearch.Frame
open BlockError Coherent CorrelationKernel
open Ledger MarginRaw PatternBound Trace
open Universal


structure Filter where
  size : Nat
  y : Seq
  pieces : Nat
  good : AP y size pieces

def invert (y : Seq) : Seq := fun i => -y i

theorem negative {y : Seq} {n k : Nat} (p : AP y n k) : AP (invert y) n k := by
  induction p with
  | nil => exact .nil _
  | atom a b h =>
    exact .atom (-a) (-b) (by intro i l;rw [invert,h i l,Int.mul_neg];omega)
  | join _ _ u v => exact .join u v

def signal (a : Filter) := cat a.size a.y zero
def pair (S : Nat) (a : Filter) :=
  cat S (signal a) (invert (signal a))
def page (S : Nat) (b : Seq) := cat S b (flip b)

theorem invTotal (n : Nat) (y : Seq) : total n (invert y)= -total n y := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total,total,ih,invert];omega

theorem laws {a : Filter} {S : Nat} (l : a.size≤S) :
    total (S+S) (pair S a)=0 ∧
    Universal.energy (pair S a) (S+S)=2*Universal.energy a.y a.size := by
  have eq (y : Seq) : sq (invert y)=sq y := by funext i;rw [sq,sq,invert,Int.neg_mul_neg]
  have z : total S (sq (signal a))=total a.size (sq a.y) := by
    rw [signal,sqCat,←Nat.add_sub_of_le l,totalCat]
    have h : total (S-a.size) (sq zero)=0 := zeros _ _ (by intros;rfl)
    rw [h,Int.add_zero]
  unfold pair Universal.energy
  rw [sqCat,totalCat,totalCat,invTotal,eq,z]
  omega

theorem signalAP {a : Filter} {S : Nat} (l : a.size≤S) :
    AP (signal a) S (a.pieces+1) := by
  have q := catAP a.good (zeroAP (S-a.size))
  rwa [Nat.add_sub_of_le l] at q


#print axioms laws
#print axioms signalAP
end TripleSearch.Frame
