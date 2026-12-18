import BankValue
namespace TripleSearch.Frame
open BlockError Coherent CorrelationKernel
open Ledger MarginRaw PatternBound Trace
open Universal


abbrev Slot := Seq × Option Filter
def room (S n : Nat) (a : Slot) :=
  match a.2 with
  | none => True
  | some f => f.size+n≤S

def spent : List Slot → Nat
  | [] => 0
  | (_,none)::t => spent t
  | (_,some a)::t => 2*(a.pieces+1)+spent t

def size (S : Nat) : List Slot → Nat
  | [] => 0
  | _::t => (S+S)+size S t

def samples (S : Nat) : List Seq → Seq
  | [] => zero
  | b::t => cat (S+S) (page S b) (samples S t)

def program (S : Nat) : List Slot → Seq
  | [] => zero
  | (_,none)::t => pad (S+S) (program S t)
  | (_,some a)::t => cat (S+S) (pair S a) (program S t)

def power : List Slot → Int
  | [] => 0
  | (_,none)::t => power t
  | (_,some a)::t => 2*Universal.energy a.y a.size+power t

def output : List Slot → Nat → Int
  | [],_ => 0
  | (_,none)::t,i => output t i
  | (b,some a)::t,i => response b a i+output t i

variable {xs : List Slot} {S n : Nat}

theorem padProgram (h : ∀ a∈xs, room S n a) (q : Nat) :
    AP (pad q (program S xs)) (q+size S xs) (1+spent xs) := by
  induction xs generalizing q with
  | nil =>
    simp only [program,size,spent,Nat.add_zero]
    apply changeAP (zeroAP q)
    intro i l; simp [pad,cat,l]
  | cons v xs ih =>
    obtain ⟨b,_|a⟩ := v
    · rw [program,addPad,size,spent,←Nat.add_assoc q (S+S)]
      exact ih (fun _ r => h _ (by simp [r])) _
    have l := h (b,some a) (by simp)
    change a.size+n≤S at l
    have z := ih (fun _ r => h _ (by simp [r])) (S-a.size)
    have part := catAP (signalAP (S:=S) (a:=a) (by omega)) (catAP (negative a.good) z)
    have eq : cat (S+S) (pair S a) (program S xs)=
        cat S (signal a) (cat a.size (invert a.y) (pad (S-a.size) (program S xs))) := by
      funext i
      unfold pair signal pad cat invert zero
      split <;> split <;> repeat' first | rfl | (split) | omega
      all_goals first | (simp <;> omega) | (congr 1;omega)
    rw [show S+(a.size+(S-a.size+size S xs))=S+S+size S xs by omega,
      show a.pieces+1+(a.pieces+(1+spent xs))=2*(a.pieces+1)+spent xs by omega] at part
    rw [program,eq,size,spent];exact catAP (zeroAP q) part

#print axioms padProgram
end TripleSearch.Frame
