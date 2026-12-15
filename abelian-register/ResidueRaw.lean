import ResidueScale
import HalfCells
namespace RegisterLimit.Weighted
open UniqueSum UniqueSum.Group
open RegisterLower (Code msg)
open Slope (mul delta delta_eq)
attribute [local instance] large small double
variable {e : Code Pair10} {dec : Pair10 → Nat} {D t w : Nat}
open Readout
variable {s : List Row} {d : Decoder}

def encode (z : Int) (b : Bool) : Pair10 :=
  (⟨(z%1024).toNat,by omega⟩,if b then 1 else 0)

def rowCode (f : Row) (i : Nat) := encode (f.m i) (f.bit i)
def program : List Row → Code Pair10
  | [] => fun _ _ => (0,0)
  | f::t => fun i => if i=t.length then rowCode f else program t i

theorem encodeAdd (x z : Int) (b c : Bool) :
    encode (x+z) (xor b c)=encode x b+encode z c := by
  apply Prod.ext
  · change (encode _ _).1 = (encode _ _).1 + (encode _ _).1
    apply Fin.ext
    rw [Fin.val_add];simp only [encode];omega
  cases b <;> cases c <;> apply Fin.ext <;> rfl

theorem before {e' : Code Pair10} {x : RegisterLower.Inputs}
    (p : ∀ i,i<t → e i=e' i) : msg t e x=msg t e' x := by
  unfold msg
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [RegisterLower.accum,RegisterLower.accum,p t (by omega),
      ih (fun i h => p i (by omega))]

theorem execute (s : List Row) (x : RegisterLower.Inputs) (p : RegisterLower.Fits s.length 255 x) :
    ∃ z b, Run s (Counting.count s.length x) z b ∧ msg s.length (program s) x=encode z b := by
  induction s with
  | nil => exact ⟨0,false,.nil,rfl⟩
  | cons f s ih =>
    rw [List.length_cons] at p ⊢
    obtain ⟨z,b,h,v⟩ := ih (fun i k => p i (by omega))
    have l := Run.cons (f:=f) (x s.length) (p _ (by omega)) h
    rw [Int.add_comm (x s.length),←Int.natCast_add] at l
    refine ⟨_,_,l,?_⟩
    have eq : msg s.length (program (f::s)) x=msg s.length (program s) x :=
      before (fun i k => by simp only [program,if_neg (show i≠s.length by omega)])
    change program (f::s) s.length (x s.length)+msg s.length (program (f::s)) x=_
    rw [eq,v,encodeAdd];simp [program,rowCode]

def lookup (d : Decoder) (p : Pair10) := (d p.1.val (decide (p.2=1))).toNat

theorem compile (p : Fits s d D) : Register.Works s.length 255 D (program s) (lookup d) := by
  intro x h
  obtain ⟨z,b,l,r⟩ := execute s x h
  have := p _ _ _ l
  rw [r,lookup]
  have eq : decide ((encode z b).2=1)=b := by cases b <;> rfl
  rw [eq]
  have e : ((encode z b).1.val:Int)=z%1024 := by unfold encode;simp only;omega
  rw [e];omega
#print axioms compile
end RegisterLimit.Weighted
