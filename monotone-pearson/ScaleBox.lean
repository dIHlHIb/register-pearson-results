import UniversalCommon
namespace TripleSearch.Frame
open BlockError Coherent CorrelationKernel
open Ledger MarginRaw PatternBound Trace
open Universal


variable {h m : Nat} {R : Int} {w y : Seq}

def box (w : Seq) (h : Nat) : Seq := fun i => total h (shift w i)
def residual (w : Seq) (h : Nat) : Seq := fun i => h*w i-box w h i

def Prefixes (w : Seq) (h : Nat) (R : Int) :=
  ∀ i n, n≤h → mag (total n (shift w i))≤R

theorem residualLimit (p : Prefixes w h R) (n : Nat) :
    mag (total n (residual w h)) ≤ h*(2*R) := by
  have z : total n (residual w h)=
      total h (fun j => total n (fun i => w i-w (j+i))) := by
    rw [swap h n (fun j i => w i-w (j+i))]
    apply congrSum;intro i _
    rw [Carrier.sub,Carrier.flat,residual,box]
    congr 1
    apply congrSum;intro j _;rw [shift,Nat.add_comm]
  rw [z]
  apply boundMag;intro j l
  rw [Carrier.sub]
  have t := gapMass p 0 j n (by omega) (by omega)
  rwa [start] at t

theorem boxPrice (p : Prefixes w h R) (y : Seq) (m : Nat) :
    Universal.inner (box w h) y m*Universal.inner (box w h) y m ≤
      m*(R*R)*Universal.energy y m := by
  apply Int.le_trans (cs _ _ _)
  apply Int.mul_le_mul_of_nonneg_right _ (energyPos _ _)
  rw [←Carrier.flat]
  apply mono
  intro j _
  have g := p j h (Nat.le_refl _)
  have a := Int.mul_le_mul g g (nn _) (Int.le_trans (nn _) g)
  rw [Lag.sqmag] at a
  exact a

def Aff (y : Seq) (m : Nat) := ∃ a d : Int, ∀ i, i<m → y i=a+i*d

theorem regroup {x y u v : Int} (a : x≤y) (b : u=x) (c : v=y) : u≤v := by omega

theorem residualPrice (p : Prefixes w h R) (a : Aff y m) (pos : 0≤R) :
    m*(Universal.inner (residual w h) y m*Universal.inner (residual w h) y m) ≤
      192*(h:Int)*h*(R*R)*Universal.energy y m := by
  cases m with
  | zero => simp [Universal.energy,total]
  | succ n =>
    obtain ⟨b,d,u⟩ := a
    have z := Int.mul_nonneg (show 0≤(h:Int) by omega) (show 0≤2*R by omega)
    have g := longBound _ y n b d (h*(2*R)) z u (residualLimit p)
    have w := Int.mul_le_mul g g (nn _) (Int.le_trans (nn _) g)
    rw [Lag.sqmag] at w
    apply Int.le_trans (Int.mul_le_mul_of_nonneg_left w (by omega))
    have l : 0≤16*(h:Int)*h*(R*R) := by
      rw [Int.mul_assoc 16]
      exact Int.mul_nonneg (Int.mul_nonneg (by decide) (RampEnergy.sqn _)) (RampEnergy.sqn _)
    have r := Int.mul_le_mul_of_nonneg_left (amplitudeCost y n b d u) l
    rw [show (192:Int)=16*12 by decide]
    apply regroup r
    · rw [show (16:Int)=2*2*2*2 by decide];ac_rfl
    · unfold Universal.energy;ac_rfl


#print axioms residualPrice
#print axioms boxPrice
end TripleSearch.Frame
