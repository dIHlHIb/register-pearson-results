import TraceNecessity
namespace TripleSearch.Trace
open BlockError Coherent CorrelationKernel

open Ledger MarginRaw
/-- A fixed signed expansion for the entire range 0..s.
At each level one column of bits is shared by all samples. -/
def digit (s a : Nat) : Int := if s-s/2≤a then 1 else 0
def rest (s a : Nat) := if s-s/2≤a then a-(s-s/2) else a

theorem digitBinary (s a : Nat) : digit s a=0 ∨ digit s a=1 := by
  unfold digit;split <;> simp

theorem radix (s a : Nat) (good : a≤s) :
    rest s a≤s/2 ∧
    ((s-s/2:Nat):Int)*(2*digit s a-1)+(2*(rest s a:Int)-(s/2:Nat))=2*a-s := by
  unfold rest digit
  split
  · simp; omega
  · simp only [Int.mul_zero,Int.zero_sub,Int.mul_neg,Int.mul_one,Int.natCast_zero];omega

def digits (s : Nat) (q : Nat → Nat) : Nat → List (Nat × Seq)
  | 0 => []
  | j+1 => (s-s/2,fun i => digit s (q i))::digits (s/2) (fun i => rest s (q i)) j

def signedSum : List (Nat × Seq) → Seq
  | [] => fun _ => 0
  | (w,b)::bs => fun i => (w:Int)*(2*b i-1)+signedSum bs i

theorem expand (s : Nat) (q : Nat → Nat) (j : Nat)
    (good : ∀ i, q i≤s) (large : s<2^j) :
    (digits s q j).length=j ∧ ((digits s q j).map Prod.fst).sum=s ∧
    (∀ b ∈ digits s q j, binary b.2) ∧
    ∀ i, signedSum (digits s q j) i=2*q i-s := by
  induction j generalizing s q with
  | zero =>
    rw [Nat.pow_zero] at large
    have t : ∀ i, q i=0 := fun i => by have := good i;omega
    simp [digits,signedSum,show s=0 by omega,t]
  | succ j ih =>
    rw [Nat.pow_succ] at large
    obtain ⟨h₁,h₂,h₃,h₄⟩ := ih (s/2) (fun i => rest s (q i)) (fun i => (radix s _ (good i)).1)
      (by omega)
    rw [digits,List.length_cons,List.map_cons,List.sum_cons,h₁,h₂]
    refine ⟨rfl,by omega,?_,?_⟩
    · intro b hb
      rcases List.mem_cons.mp hb with e|e
      · subst b;exact fun i => digitBinary _ _
      exact h₃ b e
    · intro i
      simp only [signedSum,h₄]
      exact (radix s _ (good i)).2

theorem channelSum (bs : List (Nat × Seq)) (h i : Nat) :
    total h (fun j => signedSum bs (i+j)) =
      (bs.map fun a => (a.1:Int)*total h (fun j => 2*a.2 (i+j)-1)).sum := by
  induction bs with
  | nil => simp [signedSum,Carrier.flat]
  | cons b bs ih =>
    obtain ⟨w,b⟩ := b
    simp only [List.map_cons,List.sum_cons,signedSum,Carrier.add,PatternBound.left,ih]

#print axioms radix
#print axioms expand
#print axioms channelSum
end TripleSearch.Trace
