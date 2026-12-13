import WindowLayout
import PlaceSlope
/-! From two lists of Boolean rows to the exact fixed-threshold
Pearson inequality on actual text and template samples at every shift. -/
namespace Placed
open Combined PearsonGate
variable {m d : Nat}

def test (w k : Nat) (x y : Int → Int) : Prop :=
  let xs := fun i => x ((k:Int)+i)
  let I := samples w
  passes 9999 10000 (cov I xs xs) (cov I y y) (cov I xs y)

theorem covEq (w : Nat) {f g f' g' : Int → Int}
    (e : ∀ i : Nat, f i=f' i) (h : ∀ i : Nat, g i=g' i) :
    cov (samples w) f g=cov (samples w) f' g' := by
  have same (x y : Int → Int) (ok : ∀ i : Nat, x i=y i) :
      total (samples w) x=total (samples w) y := by
    rw [sampleTotal,sampleTotal]
    exact congrArg (TentLoss.total _) (funext ok)
  unfold cov
  rw [same f f' e,same g g' h,same (fun i => f i*g i) (fun i => f' i*g' i)
    (by intro i; simp only [e,h])]

theorem atShift (A B : Rows m d) (mp : 0<m) (dp : 0<d) (hs : List Nat)
    (size : 4*Packing.budget hs=need A B) (fits : 12*span m d+8*hs.sum ≤ width m d)
    (k : Nat) (hk : k≤span m d) :
    test (width m d) k (text A) (pattern B hs) ↔ hitsAt A B k := by
  obtain ⟨p,uniq⟩ := pick mp dp k
  have len := bothLen A B p
  have xx := redGood A mp k hk
  have yy := wholeGood B mp hs fits
  have xy := allCross A B mp k hk hs p uniq
  have gate := uniform_window (4*(k:Int)+1) 1 (ext (topWave A k)) (ext (whole B hs))
    m (ones A) (ones B) (both A B p) ((k:Int)-(center d p:Int)) mp (by omega)
    (by rw [len]; exact onesBound A) (by rw [len]; exact onesBound B)
  dsimp only at gate
  rw [len] at gate
  have app := gate (asMoments xx) (asMoments yy)
  rw [asDot,asDot,asDot,xx.2.2,yy.2.2,xy,size] at app
  have final := app (by simp [mass,preEnergy,Int.add_assoc])
    (by simp [mass,preEnergy,need,Int.add_assoc]) rfl
  let xs := fun i => text A ((k:Int)+i)
  let x' := fun i => 4*i+(4*(k:Int)+1)+ext (topWave A k) i
  have eq (i : Nat) : xs i=x' i := by
    simp only [xs,x',text,ext,show ((k:Int)+(i:Int)).toNat=k+i by omega,
      windowed A k hk i,show (i:Int).toNat=i by omega]
    omega
  let y := pattern B hs
  change passes 9999 10000 (cov (samples (width m d)) xs xs)
    (cov (samples (width m d)) y y) (cov (samples (width m d)) xs y) ↔ _
  rw [covEq _ eq eq,covEq _ eq (fun i => rfl : ∀ i : Nat, y i=y i),
    selected A B k p uniq]
  exact final

/-- The same pattern and the same text work at every valid shift.
The only hypotheses are nonempty dimensions and the types of the two matrices. -/
theorem reduction (A B : Rows m d) (mp : 0<m) (dp : 0<d) :
    ∃ hs : List Nat, Packing.Greedy hs ∧ 4*Packing.budget hs=need A B ∧
      12*span m d+8*hs.sum≤width m d ∧ hs.length≤(width m d).log2+21856 ∧
      (∀ i : Int, 0≤i →
        (3≤text A (i+1)-text A i ∧ text A (i+1)-text A i≤5) ∧
        (3≤pattern B hs (i+1)-pattern B hs i ∧ pattern B hs (i+1)-pattern B hs i≤5)) ∧
      ∀ k : Nat, k≤span m d → (test (width m d) k (text A) (pattern B hs) ↔ hitsAt A B k) := by
  obtain ⟨hs,gd,en,fit,ct⟩ := fillerExists A B mp dp
  exact ⟨hs,gd,en,fit,ct,nonnegativeSlopes A B hs mp,atShift A B mp dp hs en fit⟩

#print axioms atShift
#print axioms reduction
end Placed
