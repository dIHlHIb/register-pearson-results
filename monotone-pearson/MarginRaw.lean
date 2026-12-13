import MarginEngine
import MarginError
import MarginRows
import PartExponent

/-! Literal dot products, covariance margins and the rational Pearson test.
    W is the window size. The text has W+n samples, i.e. n+1 windows. -/
namespace MarginRaw
open CorrelationKernel PieceSigns LocalDegree MarginEngine BlockError MarginRows

def shift (x : Seq) (i : Nat) : Seq := fun j => x (i+j)
def energy (x y : Seq) (W i : Nat) :=
  cov W (shift x i) (shift x i)*cov W y y

def accepted (x y : Seq) (W : Nat) (p q : Int) (i : Nat) :=
  MarginGap.test p q (energy x y W i) (6*cov W (shift x i) y)

def separated (x y : Seq) (W n G : Nat) (p q : Int) :=
  ∀ i, i≤n → MarginGap.Gap G p q (energy x y W i) (6*cov W (shift x i) y)

def packed (x y : Seq) (W : Nat) (p q : Int) (f : Seq) :=
  gate x W (total W y) (cov W y y) p q f

def numerator (x y : Seq) (W i : Nat) (f : Seq) :=
  (W:Int)*f i-6*window x W i*total W y

theorem repack (x y : Seq) (W : Nat) (p q : Int) (f : Seq) (i : Nat) :
    packed x y W p q f i=MarginGap.test p q (energy x y W i) (numerator x y W i f) := by
  unfold packed gate MarginGap.test energy numerator
  simp only [←Int.mul_assoc]
  rfl

theorem shiftSteps {W n i : Nat} {x : Seq} (steps : Steps x (n+W)) (hi : i≤n) :
    Steps (shift x i) W := by
  intro j hj
  simpa only [shift,Nat.add_assoc] using steps (i+j) (by omega)

section
variable {x y z : Seq} {W n G : Nat} {p q : Int}
variable (prod : ∀ i, conv x z (W-1+i) = total W (fun j => x (i+j)*y j))

include prod

theorem num (i : Nat) :
    numerator x y W i (data x z W) = 6*cov W (shift x i) y := by
  unfold numerator data cov LocalDegree.window shift
  rw [prod,Int.mul_sub,Int.mul_left_comm (W:Int) 6,Int.mul_assoc 6]

theorem literal (p q : Int) : accepted x y W p q=packed x y W p q (data x z W) := by
  funext i
  rw [repack,num prod]
  rfl

theorem robustness (wp : 2≤W) (gp : 0<G) (pp : 0≤p) (qp : 0<q)
    (sx : Steps x (n+W)) (sy : Steps y W) (gap : separated x y W n G p q) :
    robust x z W n G (total W y) (cov W y y) p q := by
  intro i top f err
  have xx := steepVariance W _ (shiftSteps sx top).steep
  have yy := steepVariance W _ sy.steep
  have pair := MarginError.bound (m:=6*window x W i*total W y) wp gp xx yy err
  change packed x y W p q (data x z W) i = packed x y W p q f i
  rw [repack,repack]
  exact MarginGap.stable (by omega : (0:Int)<G) pp qp pair.1
    (by rw [num prod]; exact gap i top) pair.2

theorem bounds {r s : Nat} (wp : 2≤W) (nw : n≤W) (gp : 0<G) (pp : 0≤p) (qp : 0<q)
    (sx : Steps x (n+W)) (sy : Steps y W) (gap : separated x y W n G p q)
    (hx : EventMass.Budget x (n+W+1) (4*r) 4)
    (hy : EventMass.Budget z (n+W+1) (4*s) 4) :
    let K := runs n (accepted x y W p q)
    K≤5*(1+16*(r*s)+edge r s) ∧
      ∀ B, 0<B → 16*(r*s)*G≤B^4 → K≤5*(1+65*B+edge r s) := by
  rw [literal prod]
  exact ⟨exactCount hx hy _ _ _ _,approxCount hx hy (by omega) nw gp
    (robustness prod wp gp pp qp sx sy gap)⟩

end
#print axioms literal
#print axioms robustness
#print axioms bounds
end MarginRaw
