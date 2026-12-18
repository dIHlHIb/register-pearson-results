import ScaleChunks
namespace TripleSearch.Frame
open BlockError Coherent CorrelationKernel
open Ledger MarginRaw PatternBound Trace
open Universal


variable {J m n k : Nat} {w y : Seq} {S : Scales J}

def err (S : Scales J) : Int := 768*(S.P*S.P)*(S.C*S.C)
def multiplier (S : Scales J) : Int := ((J:Int)*S.P)*((J:Int)*S.P)
def applyGain (S : Scales J) (m : Nat) (y : Seq) : Seq := fun i => gain S m*y i

theorem errPos (S : Scales J) : 0≤err S :=
  Int.mul_nonneg (Int.mul_nonneg (by decide) (RampEnergy.sqn _)) (RampEnergy.sqn _)

theorem keepPiece (S : Scales J) (a : Aff y m) : Cover S.cutoff (applyGain S m y) m 1 ∧
    Universal.energy (applyGain S m y) m ≤ multiplier S*Universal.energy y m := by
  obtain ⟨u,v,b⟩ := gainBounds S m
  refine ⟨Cover.singleton ?_,?_⟩
  · by_cases z : S.cutoff≤m
    · right;intro i _;rw [applyGain,b z,Int.zero_mul]
    obtain ⟨t,d,p⟩ := a
    left;refine ⟨by omega,.atom (gain S m*t) (gain S m*d) ?_⟩
    intro i l;rw [applyGain,p i l,Int.mul_add,Int.mul_left_comm _ (i:Int)]
  have c : sq (applyGain S m y)=fun i => gain S m*gain S m*sq y i := by
    funext i;unfold sq applyGain;ac_rfl
  unfold Universal.energy
  rw [c,PatternBound.left]
  exact Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul v v u (Int.le_trans u v)) (energyPos _ _)

theorem trimError (b : Bounds S w) (a : Aff y m) :
    let r := Universal.inner (mixed S w) y m-Universal.inner w (applyGain S m y) m
    r*r≤err S*Universal.energy y m := by
  by_cases z : m=0
  · subst m;simp [Universal.inner,Universal.energy,total]
  have l : Universal.inner w (applyGain S m y) m=gain S m*Universal.inner w y m := by
    unfold Universal.inner applyGain;rw [←PatternBound.left]
    apply congrSum;intro i _;ac_rfl
  rw [l,representation];dsimp only
  rw [show ∀ a b:Int, a+b-a=b by intros;omega]
  exact averageBound b a (by omega)

theorem mixShift (S : Scales J) (w : Seq) (n : Nat) :
    shift (mixed S w) n=mixed S (shift w n) := by
  funext i
  unfold shift mixed residual box
  simp only [move,shift,Nat.add_assoc]
  apply congrSum;intro j _;congr 3
  funext i;unfold shift;rw [Nat.add_assoc]

theorem boundsTail (b : Bounds S w) (n : Nat) : Bounds S (shift w n) := by
  intro i l
  obtain ⟨R,u,v,p⟩ := b i l
  refine ⟨R,u,v,?_⟩
  intro j k a;rw [move];exact p _ _ a


#print axioms keepPiece
#print axioms trimError
end TripleSearch.Frame
