import FrameIdentity
namespace TripleSearch.Frame
open BlockError Coherent CorrelationKernel
open Ledger MarginRaw PatternBound Trace
open Universal


def patchScore (v f : Seq) (p h s j : Nat) :=
  total h (fun k => v k*f (s+(j+k)%p))

def wholeScore (v f : Seq) (h s : Nat) :=
  total h (fun k => v k*f (s+k))

variable {f : Seq} {n : Nat}

/-- Expected squared patch score at a single offset, even at the seam. -/
theorem patchBound (a : PeriodicAt n f) (v : Seq) (p h j : Nat) :
    total n (fun s => patchScore v f p h s j * patchScore v f p h s j) ≤
      area v h * area v h * Universal.energy f n := by
  let u := fun s k => v k*f (s+(j+k)%p)
  apply bilinear n h u u
  intro i _ k _
  have e (d) : total n (sq (fun s => f (s+(j+d)%p)))≤Universal.energy f n := by
    have q : PeriodicAt n (sq f) := by intro t;unfold sq;rw [a]
    change total n (fun s => sq f (s+(j+d)%p))≤total n (sq f)
    rw [roll q];exact Int.le_refl _
  exact crossSum _ _ _ _ _ (e i) (e k)

theorem interiorEnergy (a : PeriodicAt n f) (v : Seq) (p h j : Nat)
    (b : j+h≤p) :
    total n (fun s => patchScore v f p h s j * patchScore v f p h s j) =
      Universal.energy (wholeScore v f h) n := by
  have q : PeriodicAt n (sq (wholeScore v f h)) := by
    intro t
    have r : wholeScore v f h (t+n)=wholeScore v f h t := by
      apply congrSum;intro k _;rw [show t+n+k=t+k+n by omega,a]
    unfold sq;rw [r]
  unfold Universal.energy;rw [←roll q j]
  apply congrSum;intro s _
  have e : patchScore v f p h s j=wholeScore v f h (s+j) := by
    apply congrSum;intro k l
    rw [Nat.mod_eq_of_lt (by omega : j+k<p),Nat.add_assoc]
  unfold sq;rw [e]

/-- The excess from closing each length-p patch into its own cycle
    costs at most h−1 applications of the absolute-sum bound. -/
theorem seamEnergy (a : PeriodicAt n f) (v : Seq) (p h : Nat) (b : h≤p) :
    total n (fun s => Universal.energy (patchScore v f p (h+1) s) p) ≤
      (p:Int)*Universal.energy (wholeScore v f (h+1)) n +
      (h:Int)*(area v (h+1)*area v (h+1)*Universal.energy f n) := by
  let u := fun j => total n (fun s =>
    patchScore v f p (h+1) s j*patchScore v f p (h+1) s j)
  let c := Universal.energy (wholeScore v f (h+1)) n
  let d := area v (h+1)*area v (h+1)*Universal.energy f n
  unfold Universal.energy sq
  rw [PatternBound.swap]
  change total p u≤(p:Int)*c+(h:Int)*d
  have x := splitSum (p-h) h u
  rw [Nat.sub_add_cancel b] at x
  have y : total (p-h) u=total (p-h) (fun _ => c) := by
    apply congrSum;intro j l;exact interiorEnergy a v p _ j (by omega)
  have z : total h (fun i => u (p-h+i))≤total h (fun _ => d) := by
    apply mono;intro i _;exact patchBound a v p _ _
  rw [Carrier.flat] at y z
  rw [x,y]
  exact Int.add_le_add (Int.mul_le_mul_of_nonneg_right (by omega)
    (show 0≤c from energyPos _ _)) z

#print axioms patchBound
#print axioms interiorEnergy
#print axioms seamEnergy
end TripleSearch.Frame
