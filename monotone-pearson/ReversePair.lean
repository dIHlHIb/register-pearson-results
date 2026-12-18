import MotifSum
namespace TripleSearch.Frame
open BlockError Coherent CorrelationKernel
open Ledger MarginRaw PatternBound Trace
open Universal


/-- A node stores an unnormalized mass and a signed first moment,
    scaled by a common denominator D. -/
structure Node where
  w : Int
  v : Int

def Node.ok (p : Node) (D : Int) := 0≤p.w ∧ 2*p.v≤D*p.w ∧ -(D*p.w)≤2*p.v

def updateNode (D a k L : Int) (p : Node) : Node :=
  let c := (D-a)*(D+a+k)
  ⟨(D*p.w+p.v)*c,L*p.w*c⟩

def Node.reflect (p : Node) : Node := ⟨p.w,-p.v⟩

def rightNode (D a k L : Int) (p : Node) : Node :=
  updateNode D (-a) (-k) (-L) p.reflect

theorem nextSafe (D a k L : Int) (p : Node) (h : p.ok D) (pos : 0<D)
    (u : a≤D) (v : 0≤D+a+k) (s : 4*L≤D*D) (t : -(D*D)≤4*L) :
    (updateNode D a k L p).ok D := by
  obtain ⟨w,b,c⟩ := h
  have d := Int.mul_nonneg (show 0≤D-a by omega) v
  have e := Int.mul_nonneg (Int.le_of_lt pos) w
  have g := Int.mul_le_mul_of_nonneg_right s w
  have j := Int.mul_le_mul_of_nonneg_right t w
  rw [Int.mul_assoc,Int.mul_assoc] at g
  rw [Int.neg_mul,Int.mul_assoc 4,Int.mul_assoc D] at j
  have m := Int.mul_le_mul_of_nonneg_left c (Int.le_of_lt pos)
  rw [Int.mul_neg,Int.mul_left_comm D 2] at m
  have l : 2*(L*p.w)≤D*(D*p.w+p.v) := by rw [Int.mul_add];omega
  have r : -(D*(D*p.w+p.v))≤2*(L*p.w) := by rw [Int.mul_add];omega
  unfold updateNode Node.ok
  dsimp only
  rw [←Int.mul_assoc 2,←Int.mul_assoc D,←Int.neg_mul]
  exact ⟨Int.mul_nonneg (by omega) d,Int.mul_le_mul_of_nonneg_right l d,
    Int.mul_le_mul_of_nonneg_right r d⟩

theorem safePair (D a k L : Int) (p : Node) (h : p.ok D) (pos : 0<D)
    (u : a≤D) (v : -D≤a) (g : 0≤D+a+k) (j : a+k≤D)
    (s : 4*L≤D*D) (t : 0≤L) :
    (updateNode D a k L p).ok D ∧ (rightNode D a k L p).ok D := by
  have q := RampEnergy.sqn D
  have x : p.reflect.ok D := by unfold Node.reflect Node.ok at *;dsimp only;omega
  exact ⟨nextSafe _ _ _ _ _ h pos u g s (by omega),
    nextSafe _ _ _ _ _ x pos (by omega) (by omega) (by omega) (by omega)⟩

#print axioms nextSafe
#print axioms safePair
end TripleSearch.Frame
