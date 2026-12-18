import ScaleGap
namespace TripleSearch.Frame
open BlockError Coherent CorrelationKernel
open Ledger MarginRaw PatternBound Trace
open Universal


variable {m J : Nat} {S : Scales J} {w y : Seq}

def mixed (S : Scales J) (w : Seq) : Seq :=
  fun i => total J (fun j => S.weight j*residual w (S.h j) i)

def part (S : Scales J) (w y : Seq) (m : Nat) (j : Nat) : Int :=
  S.weight j*payload w y m (S.h j)

def gain (S : Scales J) (m : Nat) : Int :=
  total J (fun j => if S.h j≤m then 0 else S.P)

theorem averageBound (b : Bounds S w) (ap : Aff y m) (pos : 0<m) :
    let r := total J (part S w y m)
    r*r ≤ 768*(S.P*S.P)*(S.C*S.C)*Universal.energy y m := by
  classical
  let E := fun j => Factor m (S.h j) J
  let B := S.P*S.P*(192*(S.C*S.C)*Universal.energy y m)
  have p : ∀ j, j<J → let d : Int := if E j then J else 1
      (d*part S w y m j)*(d*part S w y m j) ≤ B := by
    intro j l d
    obtain ⟨R,v,q,h⟩ := b j l
    have r : Factor m (S.h j) d := by
      unfold d E;split
      · assumption
      exact unitFactor _ _
    have a := Int.mul_le_mul_of_nonneg_left (mainPrice h ap v pos q r) (RampEnergy.sqn (S.weight j))
    apply regroup a
    · unfold part;ac_rfl
    unfold B
    rw [←S.whole j l];ac_rfl
  have u := oneException S.enough E (solo S.enough S.order m) p
  apply regroup u
  · rfl
  unfold B
  rw [show (768:Int)=4*192 by decide];ac_rfl

theorem gainBounds (S : Scales J) (m : Nat) :
    0≤gain S m ∧ gain S m≤J*S.P ∧ (S.cutoff≤m → gain S m=0) := by
  unfold gain
  refine ⟨nonneg _ _ (fun _ _ => by split;omega;exact S.nonneg),?_,?_⟩
  · rw [←Carrier.flat]
    apply mono;intro j _;split;exact S.nonneg;omega
  intro l
  exact zeros _ _ (by intro i u;rw [if_pos (Nat.le_trans (S.fits _ u) l)])

theorem representation (S : Scales J) (w y : Seq) (m : Nat) :
    Universal.inner (mixed S w) y m =
      gain S m*Universal.inner w y m+total J (part S w y m) := by
  unfold Universal.inner mixed gain
  simp only [←Carrier.factor]
  rw [swap m J (fun i j => S.weight j*residual w (S.h j) i*y i),←Carrier.add]
  apply congrSum;intro j u
  simp only [part,payload,Universal.inner,residual,Int.mul_sub,Int.sub_mul,
    Carrier.sub,Int.mul_assoc,PatternBound.left]
  have t := S.whole j u
  rw [←Int.mul_assoc (S.weight j) (S.h j:Int),t]
  split
  · rw [Int.mul_sub,←Int.mul_assoc (S.weight j),t,Int.zero_mul];omega
  rw [Int.mul_neg];omega


#print axioms averageBound
#print axioms representation
end TripleSearch.Frame
