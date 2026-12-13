import SlopeSpan
import SlopeWitness
import SlopePair

/-! Paths with the actual difference of two observations (no base shift). -/
namespace Slope
open UniqueSum UniqueSum.Group
variable {N : Nat} {G : Type} [Group G]

inductive Raw : List (RowN N G) → G → Nat → Nat → Prop
  | nil : Raw [] 0 0 0
  | cons {a : RowN N G} {l : List (RowN N G)} {g d : G} {u v x y : Nat}
      (hx : x≤N) (hy : y≤N) (eq : a.f x=d+a.f y)
      (p : Raw l g u v) : Raw (a::l) (d+g) (x+u) (y+v)

def Full (c r : Nat) (a : RowN N G) (d : G) :=
  a.r=r ∧ q a=c ∧ Regular a ∧ Straight a d

end Slope
