import BalancedRows

namespace Placed

private theorem waveAppend (xs ys : List Bool) (i : Nat) :
    PacketOverlap.wave (xs++ys) i =
      if i<8*xs.length then PacketOverlap.wave xs i else PacketOverlap.wave ys (i-8*xs.length) := by
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append,List.length_cons,Nat.mul_succ,PacketOverlap.wave,TentPacket.join]
    by_cases first : i<8
    · simp [first,show i<8*xs.length+8 by omega]
    · rw [if_neg first,ih]
      by_cases inside : i<8*xs.length+8
      · simp [first,inside,show i-8<8*xs.length by omega]
      · simp [inside,show ¬i-8<8*xs.length by omega,show i-8-8*xs.length=i-(8*xs.length+8) by omega]

/-- The sample phase selects a value from a fixed eighty-sample block. The
    entire sequence contributes only one Boolean lookup, or zero after its end. -/
def readBit (side : Bool) (i : Nat) : Option Bool → Int
  | none => 0
  | some x => PacketOverlap.wave (bitBlock side x) (i%80)

theorem sampleLookup (s : Bool) (i : Nat) (xs : List Bool) :
    PacketOverlap.wave (xs.flatMap (bitBlock s)) i = readBit s i (xs[i/80]?) := by
  induction xs generalizing i with
  | nil => simp [PacketOverlap.wave,readBit]
  | cons x xs ih =>
    have length : (bitBlock s x).length=10 := by cases s <;> rfl
    rw [List.flatMap_cons,waveAppend,length]
    change (if i<80 then _ else _) = _
    by_cases inside : i<80
    · simp [inside,show i/80=0 by omega,readBit,Nat.mod_eq_of_lt inside]
    · rw [if_neg inside,ih (i-80)]
      have whole : i/80=(i-80)/80+1 := by omega
      have phase : (i-80)%80=i%80 := by omega
      rw [whole,List.getElem?_cons_succ]
      cases (xs[(i-80)/80]?) <;> simp [readBit,phase]

/-- Equal-length rows are a special case of the length-independent lookup. -/
theorem localDependency (s : Bool) (i : Nat) (xs ys : List Bool) (_len : xs.length=ys.length)
    (same : xs[i/80]?=ys[i/80]?) :
    PacketOverlap.wave (xs.flatMap (bitBlock s)) i = PacketOverlap.wave (ys.flatMap (bitBlock s)) i := by
  rw [sampleLookup,sampleLookup,same]

theorem literalInput (s : Bool) (i d : Nat) : ∃ f : Option Bool → Int, ∀ xs : List Bool,
    xs.length=d → PacketOverlap.wave (xs.flatMap (bitBlock s)) i = f (xs[i/80]?) :=
  ⟨readBit s i,fun xs _ => sampleLookup s i xs⟩

#print axioms sampleLookup
#print axioms localDependency
#print axioms literalInput
end Placed
