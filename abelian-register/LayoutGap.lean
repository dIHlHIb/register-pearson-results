import LayoutOrder
namespace RegisterLimit
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero cancel)
open Slope (mul mul_add cancelR delta delta_spec delta_eq)
variable {G : Type} [Group G] {S : G → Prop} {u j k : Nat} {g x y : G}
variable {r l w : List (Nat → G)} {N E n D : Nat} {f : Nat → G}

open RegisterLower (Code msg accum Fits extend extend_msg)
open Counting (count)
variable {t m : Nat}

variable {L : List Nat} {a b c d : Nat}

theorem powSlots (b : Nat) : b+1≤2^b := by
  induction b with
  | zero => decide
  | succ b ih => rw [Nat.pow_succ];omega

theorem slotDiff (a b : Nat) :
    slots (a::List.replicate b 1)+(2^b-1-b)=slots [a,b] := by
  have h := powSlots b
  change 2^a-1+slots (List.replicate b 1)+(2^b-1-b)=2^a-1+(2^b-1+0)
  rw [(slotsOne b).1];omega

/-- Same order, same exponent, two different optimum errors. -/
theorem sameParameters (bp : 0<b) (le : b≤a) (many : slots [a,b]≤t) (N : Nat) :
    ∃ c d,
      Shape [a,b] (2^(a+b)) (2^a) ∧ Shape (a::List.replicate b 1) (2^(a+b)) (2^a) ∧
      LeastError [a,b] t N c ∧ LeastError (a::List.replicate b 1) t N d ∧
      2*c+slack N*(2^b-1-b)≤2*d+1 ∧ 2*d≤2*c+slack N*(2^b-1-b)+1 := by
  obtain ⟨s,u⟩ := shareShape bp le
  have diff := slotDiff a b
  have fit : slots (a::List.replicate b 1)≤t := by omega
  have x := priceOptimal (N:=N) many
  have y := priceOptimal (N:=N) fit
  refine ⟨_,_,s,u,x,y,?_⟩
  have h := exactRounding many x
  have j := exactRounding fit y
  have eq := congrArg (fun n => slack N*n) diff
  dsimp only at eq
  rw [Nat.mul_add] at eq
  omega

/-- Any estimate common to both layouts incurs at least one quarter
    of the lost savings, allowing one unit for rounding. -/
theorem unavoidable {z δ : Int} (bp : 0<b) (le : b≤a) (many : slots [a,b]≤t)
    (rule : ∀ (L : List Nat) (d : Nat), Shape L (2^(a+b)) (2^a) → LeastError L t N d →
      z-δ≤d ∧ (d:Int)≤z+δ) :
    ((slack N*(2^b-1-b):Nat):Int)≤4*δ+1 := by
  obtain ⟨c,d,sa,sb,x,y,u,_⟩ := sameParameters bp le many N
  have := rule _ _ sa x
  have := rule _ _ sb y
  omega
#print axioms sameParameters
#print axioms unavoidable

example : LeastError [4,4] 256 255 30720 := priceOptimal (by decide)
example : LeastError [4,1,1,1,1] 256 255 31424 := priceOptimal (by decide)
example : LeastError [6,5] 256 255 26624 := priceOptimal (by decide)
example : LeastError [6,1,1,1,1,1] 256 255 28288 := priceOptimal (by decide)

end RegisterLimit
