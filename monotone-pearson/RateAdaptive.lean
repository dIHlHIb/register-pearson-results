import RateChunks
namespace TripleSearch.Frame
open BlockError Coherent CorrelationKernel
open Ledger MarginRaw PatternBound Trace
open Universal


/-- At every site of a selected interval the envelope dominates
    the entire energy of the projected vector on that interval. -/
inductive Envelope : Seq → Seq → Nat → Nat → Prop
  | nil (z h : Seq) : Envelope z h 0 0
  | single {z h : Seq} {m : Nat} :
      (∀ i, i<m → Universal.energy z m≤h i) → Envelope z h m 1
  | join {z h : Seq} {n m k l : Nat} :
      Envelope z h n k → Envelope (shift z n) (shift h n) m l →
      Envelope z h (n+m) (k+l)

def billAt (h e : Seq) (m : Nat) := total m (fun i => h i*sq e i)

theorem adaptive {z h : Seq} {m k : Nat} (p : Envelope z h m k) (e : Seq) :
    0≤billAt h e m ∧
      Universal.inner z e m*Universal.inner z e m≤(k:Int)*billAt h e m := by
  induction p generalizing e with
  | nil => simp [billAt,total,Universal.inner]
  | @single z h m w =>
    have b : Universal.energy z m*Universal.energy e m≤billAt h e m := by
      unfold billAt Universal.energy;rw [←PatternBound.left]
      apply mono;intro i s
      exact Int.mul_le_mul_of_nonneg_right (w i s) (RampEnergy.sqn _)
    rw [Int.natCast_one,Int.one_mul]
    exact ⟨Int.le_trans (Int.mul_nonneg (energyPos _ _) (energyPos _ _)) b,
      Int.le_trans (cs _ _ _) b⟩
  | @join z h n m k l _ _ left right =>
    obtain ⟨a,u⟩ := left e
    obtain ⟨b,v⟩ := right (shift e n)
    have t : billAt h e (n+m)=billAt h e n+billAt (shift h n) (shift e n) m := by
      unfold billAt;rw [splitSum];rfl
    rw [t,Int.natCast_add,Universal.expand]
    refine ⟨Int.add_nonneg a b,?_⟩
    simpa only [Int.one_mul] using Lag.glue 1 k l _ _ _ _ (by decide) (by omega) (by omega) a b
      (by rw [Int.one_mul];exact u) (by rw [Int.one_mul];exact v)

theorem fixedAverage (m n : Nat) (h : Nat → Seq) (e : Seq) (A : Int)
    (lim : ∀ i, i<n → total m (fun j => h j i)≤A) :
    total m (fun j => billAt (h j) e n)≤A*Universal.energy e n := by
  unfold billAt Universal.energy
  rw [PatternBound.swap,←PatternBound.left]
  apply mono;intro i t
  dsimp only
  rw [Carrier.factor]
  exact Int.mul_le_mul_of_nonneg_right (lim i t) (RampEnergy.sqn _)

#print axioms adaptive
#print axioms fixedAverage
end TripleSearch.Frame
