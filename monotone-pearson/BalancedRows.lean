import WindowBasis

namespace Placed

def bitBlock (side x : Bool) : List Bool :=
  if side then [x,false,false,false,!x,false,false,false,true,false]
  else [x,false,!x,false,false,false,true,false,false,false]

private theorem blockLength (s x : Bool) : (bitBlock s x).length=10 := by
  cases s <;> rfl

private theorem blockCount (s x : Bool) : cnt (bitBlock s x)=2 := by
  cases s <;> cases x <;> decide

private theorem expandedLength (s : Bool) (xs : List Bool) :
    (xs.flatMap (bitBlock s)).length=10*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [blockLength,ih,Nat.mul_succ,Nat.add_comm]

def expand {m d : Nat} (side : Bool) (A : Rows m d) : Rows m (10*d) where
  bits i := (A.bits i).flatMap (bitBlock side)
  len i := by rw [expandedLength,A.len]

private theorem countAppend (xs ys : List Bool) : cnt (xs++ys)=cnt xs+cnt ys := by
  simp [cnt,List.filter_append]

private theorem expandedCount (s : Bool) (xs : List Bool) :
    cnt (xs.flatMap (bitBlock s))=2*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [countAppend,blockCount,ih,Nat.mul_succ,Nat.add_comm]

theorem balancedOnes {m d : Nat} (s : Bool) (A : Rows m d) :
    ones (expand s A)=m*(2*d) := by
  have constant {α : Type} (ls : List α) (v : Nat) :
      (ls.map (fun _ => v)).sum=ls.length*v := by
    induction ls with
    | nil => simp
    | cons a ls ih => simp [ih,Nat.succ_mul,Nat.add_comm]
  simp [ones,expand,expandedCount,A.len,constant]

private theorem prefixHits (x y : Bool) (xs ys : List Bool) :
    OVGate.hits (((bitBlock false x)++xs).zip ((bitBlock true y)++ys)) =
      (if x && y then 1 else 0)+OVGate.hits (xs.zip ys) := by
  cases x <;> cases y <;> simp [bitBlock,OVGate.hits,List.zip,List.zipWith,Nat.add_comm]

private theorem hitsCons (x y : Bool) (xs ys : List Bool) :
    OVGate.hits ((x::xs).zip (y::ys))=(if x && y then 1 else 0)+OVGate.hits (xs.zip ys) := by
  cases x <;> cases y <;> simp [OVGate.hits,List.zip,List.zipWith,Nat.add_comm]

private theorem expandedHits (xs ys : List Bool) :
    OVGate.hits ((xs.flatMap (bitBlock false)).zip (ys.flatMap (bitBlock true))) =
      OVGate.hits (xs.zip ys) := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys => rw [List.flatMap_cons,List.flatMap_cons,prefixHits,hitsCons,ih]

theorem balancedHits {m d : Nat} (A B : Rows m d) (p : Alignments.Pair m m) :
    OVGate.hits (both (expand false A) (expand true B) p)=OVGate.hits (both A B p) :=
  expandedHits _ _

def allTrue (m d : Nat) : Rows m d where
  bits _ := List.replicate d true
  len _ := by simp

theorem countAgainst {m d : Nat} (A : Rows m d) (p : Alignments.Pair m m) :
    OVGate.hits (both A (allTrue m d) p)=cnt (A.bits p.1) := by
  have onesRow (xs : List Bool) : OVGate.hits (xs.zip (List.replicate xs.length true))=cnt xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.length_cons,List.replicate_succ,hitsCons,ih]
      cases x <;> simp [cnt,Nat.add_comm]
  simpa only [both,allTrue,A.len] using onesRow (A.bits p.1)

#print axioms balancedOnes
#print axioms balancedHits
#print axioms countAgainst
end Placed
