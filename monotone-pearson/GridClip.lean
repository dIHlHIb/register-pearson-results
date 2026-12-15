import GridResidual
import BinaryYoung
import BoxCertificate

namespace GridSearch
open Coherent CorrelationKernel MarginRaw BlockError Carrier PieceSigns PatternBound PatternBound.Bounded
variable {x y u v a b : Seq} {n i j k w h t e : Nat}

def clip (B : Int) (x : Seq) : Seq := fun i => max (-B) (min B (x i))

theorem clipMono (B u v : Int) (le : u≤v) :
    max (-B) (min B u) ≤ max (-B) (min B v) := by
  simp only [Int.max_def,Int.min_def]
  repeat' first | omega | split

theorem singleTV {B : Int} (pos : 0≤B) (ord : ordered x n) :
    lengthTV (clip B x) n ≤ 4*B := by
  have o : ordered (clip B x) n := by
    rcases ord with p|p
    · exact Or.inl (fun i h => clipMono _ _ _ (p i h))
    exact Or.inr (fun i h => clipMono _ _ _ (p i h))
  have a (i : Nat) : -B≤clip B x i ∧ clip B x i≤B := by
    simp only [clip,Int.max_def,Int.min_def]; split <;> split <;> omega
  have b := a 0
  have c := a n
  rw [lengthTV,walkMono o]
  unfold mag; split <;> split <;> split <;> omega

theorem clipTV {B : Int} (pos : 0≤B) (p : Parts x (n+1) k) :
    lengthTV (clip B x) n ≤ (k:Int)*(4*B) := by
  generalize z : n+1=w at p
  induction p generalizing n with
  | single f m o =>
    rw [show n=m by omega]
    simpa using singleTV pos o
  | @join f u m s head tail ih =>
    rw [show n=m+1+u by omega]
    apply Int.le_trans (combineWalk _ _ _)
    have a := singleTV pos head
    have b := ih (n:=u) rfl
    change lengthTV (shift (clip B f) (m+1)) u ≤ _ at b
    simp only [Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul]
    omega

theorem tailCost {B : Int} (pos : 0≤B) (n : Nat) (x : Seq) :
    (B+1)*dist n x (clip B x) ≤ total n (sq x) := by
  unfold dist Bounded.mass
  rw [←left]
  apply mono
  intro i _
  have lemma1 (v : Int) (p : B<v) : (B+1)*mag (v-B) ≤ v*v := by
    rw [show mag (v-B)=v-B by unfold mag; split <;> omega]
    exact Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
  by_cases a : B<x i
  · have e : clip B x i=B := by
      simp only [clip,Int.max_def,Int.min_def]; split <;> split <;> omega
    dsimp only; rw [e]; exact lemma1 _ a
  by_cases b : x i< -B
  · have e : clip B x i= -B := by
      simp only [clip,Int.max_def,Int.min_def]; split <;> split <;> omega
    have s := lemma1 (-x i) (by omega)
    dsimp only; rw [e,show mag (x i- -B)=mag (-x i-B) by unfold mag; split <;> split <;> omega]
    rwa [Int.neg_mul_neg] at s
  have e : clip B x i=x i := by
    simp only [clip,Int.max_def,Int.min_def]; split <;> split <;> omega
  dsimp only; rw [e,Int.sub_self,show mag 0=0 by decide,Int.mul_zero]
  exact RampEnergy.sqn _

/-- Optimize the integral clipping threshold without square roots. -/
theorem optimize {C A Y : Int} (p : 0<A) (c : 0≤C)
    (fees : ∀ B : Int, 0≤B → ∃ m, C≤m+B*A ∧ (B+1)*m≤Y) :
    C*C ≤ 4*(A*Y) := by
  let B := C/(2*A)
  have h : 0<2*A := by omega
  have q : 0≤B := Int.ediv_nonneg c (by omega)
  obtain ⟨m,u,v⟩ := fees B q
  have bb : B*(2*A)≤C := Int.ediv_mul_le C (by omega)
  have lo : C<(B+1)*(2*A) := (Int.ediv_lt_iff_lt_mul h).mp (by unfold B; omega)
  rw [Int.mul_left_comm] at bb
  have a := Int.mul_le_mul_of_nonneg_left (show C≤2*m by omega)
    (show 0≤B+1 by omega)
  rw [Int.mul_left_comm] at a
  have z := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt lo) c
  rw [show (B+1)*(2*A)*C=2*(A*((B+1)*C)) by ac_rfl] at z
  have w := Int.mul_le_mul_of_nonneg_left (show (B+1)*C≤2*Y by omega) (Int.le_of_lt p)
  rw [Int.mul_left_comm A 2 Y] at w
  omega

#print axioms clipTV
#print axioms tailCost
#print axioms optimize
end GridSearch
