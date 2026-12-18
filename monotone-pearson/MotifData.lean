import MotifEnergy
namespace TripleSearch.Frame
open BlockError Coherent CorrelationKernel
open Ledger MarginRaw PatternBound Trace
open Universal


def values (v : Vec) : Seq := fun i => v[i]?.getD 0

def isLine (v : Vec) : Prop :=
  ∀ i : Fin v.length, values v i=values v 0+i.val*(values v 1-values v 0)

instance (v : Vec) : Decidable (isLine v) := by unfold isLine;infer_instance

theorem validLine (v : Vec) (p : isLine v) : AP (values v) v.length 1 :=
  .atom _ _ (fun i l => p ⟨i,l⟩)

theorem validLines (vs : List Vec) (p : ∀ v∈vs, isLine v) :
    AP (values vs.flatten) vs.flatten.length vs.length := by
  induction vs with
  | nil => exact .nil _
  | cons v vs ih =>
    rw [List.flatten_cons,List.length_append,List.length_cons,Nat.add_comm vs.length]
    apply AP.join
    · apply changeAP (validLine v (p v (by simp)))
      intro i l;simp [values,List.getElem?_append_left l]
    apply changeAP (ih (fun _ m => p _ (by simp [m])))
    intro i l
    simp only [values,shift,List.getElem?_append_right (show v.length≤v.length+i by omega),
      Nat.add_sub_cancel_left]

def convolution : Vec → Vec → Vec
  | [],_ => []
  | a::x,y => add (mul a y) (0::convolution x y)

structure Motif where
  weight : Int
  bits : Vec
  lines : List Vec

def Motif.coeff (r : Motif) := convolution r.bits r.lines.flatten.reverse
def Motif.bill (r : Motif) :=
  ((r.lines.length:Int)+1)*Universal.energy (values r.lines.flatten) r.lines.flatten.length
def Motif.ceiling (r : Motif) := (r.coeff.map mag).sum
def Motif.genuine (r : Motif) :=
  0<r.weight ∧ 0<r.bits.length ∧ (∀ a∈r.bits, a=1 ∨ a= -1) ∧
    0<r.bill ∧ (∀ a∈r.lines, 0<a.length ∧ isLine a)
instance (r : Motif) : Decidable r.genuine := by unfold Motif.genuine;infer_instance

def evaluate (d : List Motif) (cost : Motif → Int) :=
  (d.map (fun r => r.weight*r.bits.length*cost r)).sum

def price (d : List Motif) := evaluate d Motif.bill
def overhead (d : List Motif) := evaluate d (fun r => r.ceiling*r.ceiling)

def gram : List Motif → Vec
  | [] => []
  | r::d => add (mul r.weight (auto r.coeff)) (gram d)

def valid (d : List Motif) (D P Z : Int) :=
  (∀ r∈d, r.genuine) ∧ (gram d).head?=some D ∧
  (∀ a∈(gram d).tail, a=0) ∧ price d=P ∧ overhead d=Z

instance (d : List Motif) (D P Z : Int) : Decidable (valid d D P Z) := by
  unfold valid;infer_instance


#print axioms validLines
end TripleSearch.Frame
