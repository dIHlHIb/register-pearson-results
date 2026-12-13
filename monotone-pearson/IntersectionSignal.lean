import OVSignal
import ThresholdWindow
import BalancedRows
import SparseShape

namespace Placed
open Combined PearsonGate
variable {m d : Nat}

def target (m d a b H : Nat) :=
  let V := baseline (width m d)
  filler V (E (16*d)-4*H) (preEnergy V m d a) (preEnergy V m d b)

theorem intersection (A B : Rows m d) (mp : 0<m) (dp : 0<d) (hs : List Nat)
    (H : Nat) (small : H<d)
    (size : 4*Packing.budget hs=target m d (ones A) (ones B) H)
    (fits : 12*span m d+8*hs.sum ≤ width m d) (k : Nat) (hk : k≤span m d) :
    test (width m d) k (text A) (pattern B hs) ↔
      ∃ p : Alignments.Pair m m, k=center d p ∧ OVGate.hits (both A B p)≤H := by
  obtain ⟨p,uniq⟩ := pick mp dp k
  have len := bothLen A B p
  have xx := redGood A mp k hk
  have yy := wholeGood B mp hs fits
  have xy := allCross A B mp k hk hs p uniq
  have gate := threshold_window (4*(k:Int)+1) 1 (ext (topWave A k)) (ext (whole B hs))
    m (ones A) (ones B) (both A B p) ((k:Int)-(center d p:Int)) H (by omega) mp (by omega)
    (by rw [len]; exact onesBound A) (by rw [len]; exact onesBound B)
  dsimp only at gate
  rw [len] at gate
  have app := gate (asMoments xx) (asMoments yy)
  rw [asDot,asDot,asDot,xx.2.2,yy.2.2,xy,size] at app
  have final := app (by simp [mass,preEnergy,Int.add_assoc])
    (by simp [mass,preEnergy,target,Int.add_assoc]) rfl
  let xs := fun i => text A ((k:Int)+i)
  let x' := fun i => 4*i+(4*(k:Int)+1)+ext (topWave A k) i
  have eq (i : Nat) : xs i=x' i := by
    simp only [xs,x',text,ext,show ((k:Int)+(i:Int)).toNat=k+i by omega,
      windowed A k hk i,show (i:Int).toNat=i by omega]
    omega
  let y := pattern B hs
  change passes 9999 10000 (cov (samples (width m d)) xs xs)
    (cov (samples (width m d)) y y) (cov (samples (width m d)) xs y) ↔ _
  rw [covEq _ eq eq,covEq _ eq (fun i => rfl : ∀ i : Nat, y i=y i)]
  refine final.trans ?_
  constructor
  · rintro ⟨eqk,h⟩
    exact ⟨p,by omega,h⟩
  · rintro ⟨q,eqk,h⟩
    have eqp := uniq q (nearAt d k q eqk)
    subst q
    exact ⟨by omega,h⟩

/-- At each fixed input size and threshold, one common padding list
works for every pair of matrices. No count of the input bits is needed. -/
theorem independent (m d H : Nat) (mp : 0<m) (dp : 0<d) (small : H≤d) :
    ∃ hs : List Nat, Packing.Greedy hs ∧
      12*span m (10*d)+8*hs.sum≤width m (10*d) ∧
      hs.length≤(width m (10*d)).log2+21856 ∧
      ∀ (A B : Rows m d) (k : Nat), k≤span m (10*d) →
        (test (width m (10*d)) k (text (expand false A)) (pattern (expand true B) hs) ↔
         ∃ p : Alignments.Pair m m, k=center (10*d) p ∧ OVGate.hits (both A B p)≤H) := by
  let W := width m (10*d)
  let V := baseline W
  have pos : 0<10*d := by omega
  have mass : m*(2*d)≤m*(10*d) := Nat.mul_le_mul_left _ (by omega)
  have ok := threshold_pad m (10*d) _ _ H mp pos mass mass (by omega)
  have var : 3*V≤4*W^3 := by unfold V baseline; omega
  obtain ⟨hs,greedy,cost,fit,limit⟩ := Packing.pack_with_log (span m (10*d)) W V
    (target m (10*d) (m*(2*d)) (m*(2*d)) H) rfl var ok.2 ok.1
  refine ⟨hs,greedy,fit,limit,?_⟩
  intro A B k hk
  have fee : 4*Packing.budget hs=target m (10*d) (ones (expand false A)) (ones (expand true B)) H := by
    rw [balancedOnes,balancedOnes]; exact cost
  rw [intersection _ _ mp pos hs H (by omega) fee fit k hk]
  simp only [balancedHits]

def anyMatch (m d : Nat) (x y : Int → Int) :=
  ∃ k, k≤span m d ∧ test (width m d) k x y

theorem countCut (d H : Nat) (dp : 0<d) (small : H≤d) :
    ∃ hs : List Nat, hs.length≤(width 1 (10*d)).log2+21856 ∧
      ∀ A : Rows 1 d,
      (anyMatch 1 (10*d) (text (expand false A)) (pattern (expand true (allTrue 1 d)) hs)
       ↔ cnt (A.bits 0)≤H) := by
  obtain ⟨hs,_,_,size,run⟩ := independent 1 d H (by decide) dp small
  refine ⟨hs,size,?_⟩
  intro A
  constructor
  · rintro ⟨k,hk,h⟩
    obtain ⟨p,_,cut⟩ := (run _ _ _ hk).mp h
    rw [countAgainst,Subsingleton.elim p.1 (0 : Fin 1)] at cut
    exact cut
  · intro cut
    refine ⟨0,Nat.zero_le _,(run _ _ _ (Nat.zero_le _)).mpr ⟨(0,0),?_,?_⟩⟩
    · simp [center,Alignments.offset,Alignments.rank]
    · rw [countAgainst]; exact cut

#print axioms intersection
#print axioms independent
#print axioms countCut
end Placed
