import TraceAverage
namespace TripleSearch.Trace
open BlockError Coherent CorrelationKernel

open PatternBound

/-- The finite sum of min(4^j U,V)/2^j in units of 2^(-J). -/
def envelope (U V : Int) : Nat → Int
  | 0 => min U V
  | j+1 => (2:Int)^(j+1)*min U V+envelope (4*U) V j

theorem dyPos (j : Nat) : 0<(2:Int)^j := by
  induction j with
  | zero => decide
  | succ j ih => rw [Int.pow_succ]; omega

theorem smallSum (U V : Int) (u : 0≤U) (v : 0≤V) (j : Nat) :
    0≤envelope U V j ∧ envelope U V j≤2*((2:Int)^j*V) := by
  induction j generalizing U with
  | zero => simp [envelope]; omega
  | succ j ih =>
    have t := ih (4*U) (by omega)
    have h := Int.mul_le_mul_of_nonneg_left (show min U V≤V by omega) (Int.le_of_lt (dyPos j))
    have h' := Int.mul_nonneg (Int.le_of_lt (dyPos j)) (show 0≤min U V by omega)
    rw [envelope,Int.pow_succ,Int.mul_comm _ 2,Int.mul_assoc,Int.mul_assoc 2]
    omega

theorem squareMono {x y : Int} (hx : 0≤x) (xy : x≤y) : x*x≤y*y :=
  Int.mul_le_mul xy xy hx (by omega)

theorem corner (U V : Int) (u : V≤U) (v : U≤4*V) :
    (2*V+U)*(2*V+U)≤9*(U*V) := by
  have := Int.mul_nonneg (show 0≤U-V by omega) (show 0≤4*V-U by omega)
  simp only [Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,Int.mul_assoc,
    Int.mul_left_comm V 4,Int.mul_left_comm U 4,Int.mul_left_comm U 2,Int.mul_left_comm V 2,Int.mul_comm V U] at *
  omega

theorem tailCase (U V : Int) (u : 0≤U) (v : 0≤V) (cut : U≤4*V) (j : Nat) (w : V≤U) :
    (envelope U V j+2^j*U)*(envelope U V j+2^j*U)≤
      (2:Int)^j*2^j*(9*(U*V)) := by
    have ⟨a,b⟩ := smallSum U V u v j
    have c := Int.mul_nonneg (Int.le_of_lt (dyPos j)) u
    apply Int.le_trans (squareMono (by omega)
      (show envelope U V j+2^j*U≤2^j*(2*V+U) by
        rw [Int.mul_add,Int.mul_left_comm _ 2]; omega))
    rw [show (2:Int)^j*(2*V+U)*(2^j*(2*V+U))=2^j*2^j*((2*V+U)*(2*V+U)) by ac_rfl]
    exact Int.mul_le_mul_of_nonneg_left (corner U V w cut) (RampEnergy.sqn _)

theorem nearSum (U V : Int) (u : 0≤U) (v : 0≤V) (cut : U≤4*V) (j : Nat) :
    (envelope U V j+2^j*U)*(envelope U V j+2^j*U)≤
      (2:Int)^j*2^j*(9*(U*V)) := by
  induction j generalizing U with
  | zero =>
    by_cases w : V≤U
    · exact tailCase U V u v cut 0 w
    have := Int.mul_le_mul_of_nonneg_left (show U≤V by omega) u
    have := RampEnergy.sqn U
    simp only [envelope,show min U V=U by omega,Int.pow_zero,Int.one_mul,Int.add_mul,Int.mul_add]
    omega
  | succ j ih =>
    by_cases w : V≤U
    · exact tailCase U V u v cut _ w
    have t := ih (4*U) (by omega) (by omega)
    rw [envelope,show min U V=U by omega,Int.pow_succ]
    rw [show (2:Int)^j*2*U+envelope (4*U) V j+2^j*2*U=
      envelope (4*U) V j+2^j*(4*U) by
        rw [Int.mul_left_comm _ 4,Int.mul_comm _ 2,Int.mul_assoc];omega]
    rw [show (2:Int)^j*2*(2^j*2)*(9*(U*V))=2^j*2^j*(9*(4*U*V)) by
      rw [show (4:Int)=2*2 by decide];ac_rfl]
    exact t

theorem scaleBound (U V : Int) (u : 0≤U) (v : 0≤V) (j : Nat) :
    envelope U V j*envelope U V j≤(2:Int)^j*2^j*(9*(U*V)) := by
  have ⟨a,b⟩ := smallSum U V u v j
  by_cases w : U≤4*V
  · have := Int.mul_nonneg (Int.le_of_lt (dyPos j)) u
    exact Int.le_trans (squareMono a (show envelope U V j≤envelope U V j+2^j*U by omega))
      (nearSum _ _ u v w j)
  apply Int.le_trans (squareMono a b)
  rw [show 2*((2:Int)^j*V)*(2*(2^j*V))=2^j*2^j*(2*2*(V*V)) by ac_rfl]
  apply Int.mul_le_mul_of_nonneg_left _ (RampEnergy.sqn _)
  have := Int.mul_le_mul_of_nonneg_right (show V≤U by omega) v
  have := RampEnergy.sqn V
  omega

#print axioms smallSum
#print axioms corner
#print axioms nearSum
#print axioms scaleBound
end TripleSearch.Trace
