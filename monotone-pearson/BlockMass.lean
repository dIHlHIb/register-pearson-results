import BlockSeam
namespace TripleSearch.Frame
open BlockError Coherent CorrelationKernel
open Ledger MarginRaw PatternBound Trace
open Universal


def patchMass (f : Seq) (p i : Nat) := total p (fun j => mag (f (i+j)))

/-- Average mass is preserved by selecting a patch at every origin.
    The lower bound also holds when some of the patches vanish. -/
theorem patchJensen {f : Seq} {n : Nat} (a : PeriodicAt n f) (p : Nat) :
    ((p:Int)*area f n)*((p:Int)*area f n)≤(n:Int)*Universal.energy (patchMass f p) n := by
  have u : PeriodicAt n (fun i => mag (f i)) := by intro i;dsimp only;rw [a]
  have h : Universal.inner (fun _ => 1) (patchMass f p) n=(p:Int)*area f n := by
    simp only [Universal.inner,Int.one_mul,patchMass]
    rw [PatternBound.swap,←Carrier.flat]
    apply congrSum;intro i _
    exact roll u i
  have e : Universal.energy (fun _ => 1) n=(n:Int) := by
    change total n (fun _ => (1:Int)*1)=(n:Int)
    rw [Carrier.flat,Int.one_mul,Int.mul_one]
  rw [←h,←e]
  exact cs _ _ _

/-- If the base quadratic form dominates a times squared norm,
    absorb the seam penalty into its price. -/
theorem absorbSeam {a A p K E localPrice required : Int}
    (pos : 0≤a) (c : 0≤A) (pd : a*E≤K)
    (h : localPrice≤p*K+A*E) (g : required≤localPrice) :
    a*required≤(a*p+A)*K := by
  have b := Int.mul_le_mul_of_nonneg_left (Int.le_trans g h) pos
  rw [Int.mul_add,←Int.mul_assoc,Int.mul_left_comm a A] at b
  rw [Int.add_mul]
  exact Int.le_trans b (Int.add_le_add (Int.le_refl _) (Int.mul_le_mul_of_nonneg_left pd c))

#print axioms patchJensen
#print axioms absorbSeam
end TripleSearch.Frame
