import WirePhases
namespace RegisterLimit.Binary
open UniqueSum UniqueSum.Group
open RegisterLower (Code msg Inputs)
open Counting (count)
open Weighted
attribute [local instance] small laneGroup dualGroup
variable {B N D t k J i j : Nat} {e : Code (Dual J)} {x : Inputs}

open Slope.Grid Readout
variable {p Q : Nat} {r a : Int} {w : Nat → Mask} {dec : Dual J → Nat} {q : Nat → Int}

/-- An optimal estimate with fewer than 7t-334 relevant input bits has
    an equivalent implementation on the same bits. Outside at most 302
    rows the main projection is division by 52 with a small phase.
    With at most 6t+s bits, all but at most 334+s rows need just one of
    two phases. The bit coordinate itself need not have a unique form. -/
theorem sparseImplementation {s : Nat} (big : 7≤k)
    (fit : Register.Works (4*2^k) 255 D e dec)
    (width : J=k+4) (cost : 2*D+2≤204*2^k)
    (dependsOn : Reads (4*2^k) w e dec)
    (bound : reads w (4*2^k)≤6*(4*2^k)+s) (small : 334+s<4*2^k) :
    ∃ f : Code (Dual J), Register.Works (4*2^k) 255 D f dec ∧
      (∀ i, LocalBits (w i) (f i)) ∧
      (∀ x, RegisterLower.Fits (4*2^k) 255 x →
        dec (msg (4*2^k) e x)=dec (msg (4*2^k) f x)) ∧
      SparseGrid (2^k) (4*2^k) (32+s) f := by
  have v : 2^J=16*2^k := by rw [width];exact Readout.widePower rfl 4
  have y := omissionBound fit dependsOn
  have b := lowBill (w:=w) (t:=4*2^k) (by omega)
  obtain ⟨f,g,l,h⟩ := restrictSame dependsOn fit
  obtain ⟨r,a,i,j,m,n⟩ := sparseAxis big g width cost l (by omega)
  exact ⟨f,g,l,h,r,a,i,j,m,n.reduce (by omega) (fun _ x => x)⟩

#print axioms sparseImplementation
end RegisterLimit.Binary
