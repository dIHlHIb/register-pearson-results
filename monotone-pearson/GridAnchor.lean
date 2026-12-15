import GridRepair
import BinaryYoung
import BoxCertificate

namespace GridSearch
open Coherent CorrelationKernel MarginRaw BlockError Carrier PieceSigns PatternBound PatternBound.Bounded
variable {x y u v a b : Seq} {n i j k w h t e : Nat}

def blocks (h : Nat) (x : Seq) : Seq := fun j => total h (shift x (h*j))
def dist (n : Nat) (x z : Seq) := Bounded.mass n (fun j => x j-z j)
def sample (h : Nat) (z : Seq) : Seq := fun j => (h:Int)*z (h*j)
def toll (h k : Nat) (x z : Seq) := dist (h*k) x z + (h:Int)*lengthTV z (h*k)

theorem tri (a b c : Int) : mag (a-c)≤mag (a-b)+mag (b-c) := by
  unfold mag; split <;> split <;> split <;> omega

theorem compareWalk (k : Nat) (x z : Seq) :
    mag (x 0)+walk x k+mag (x k-z k) ≤ mag (z 0)+walk z k + 2*dist (k+1) x z := by
  induction k with
  | zero =>
    simp only [dist,Bounded.mass,walk,total,Nat.zero_eq,
      Int.add_zero,Int.zero_add]
    have := tri (x 0) (z 0) 0; simp only [Int.sub_zero] at this; omega
  | succ k ih =>
    have e := tri (x k) (z k) (x (k+1))
    have f := tri (z k) (z (k+1)) (x (k+1))
    have aux (a b : Int) : mag (a-b)=mag (b-a) := by
      unfold mag; split <;> split <;> omega
    rw [aux (z (k+1))] at f
    unfold walk dist Bounded.mass at *
    rw [total,total,total]
    dsimp only at *
    omega

theorem compareTV (k : Nat) (x z : Seq) :
    lengthTV x k ≤ lengthTV z k + 2*dist (k+1) x z := by
  have e := tri (x k) (z k) 0
  simp only [Int.sub_zero] at e
  have := compareWalk k x z
  unfold lengthTV
  omega

theorem stroll (z : Seq) (n : Nat) : mag (z 0-z n)≤walk z n := by
  induction n with
  | zero => simp [mag,walk,total]
  | succ n ih =>
    have a := tri (z 0) (z n) (z (n+1))
    change _ ≤ walk z n + mag (z n-z (n+1))
    omega

theorem subsample (h k : Nat) (z : Seq) :
    lengthTV (sample h z) k ≤ (h:Int)*lengthTV z (h*k) := by
  have step : walk (sample h z) k ≤ (h:Int)*walk z (h*k) := by
    induction k with
    | zero => simp [walk,total]
    | succ k ih =>
      have r := Int.mul_le_mul_of_nonneg_left (stroll (shift z (h*k)) h)
        (show (0:Int)≤h by omega)
      simp only [shift,Nat.add_zero] at r
      change walk (sample h z) k+mag ((h:Int)*z (h*k)-(h:Int)*z (h*(k+1)))≤_
      rw [←Int.mul_sub,magMul,show mag (h:Int)=(h:Int) by unfold mag; split <;> omega,
        Nat.mul_succ]
      unfold walk at *
      rw [splitSum,Int.mul_add]
      simp only [shift,Nat.add_assoc] at *
      omega
  unfold lengthTV
  simp only [sample,magMul,show mag (h:Int)=(h:Int) by unfold mag; split <;> omega,
    Nat.mul_zero,Int.mul_add]
  omega

theorem chunks (h k : Nat) (f : Seq) :
    total (h*k) f=total k (blocks h f) := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    rw [Nat.mul_succ,splitSum,ih,total]; rfl

theorem driftBlock (h : Nat) (x z : Seq) :
    dist h x (fun _ => z 0) ≤ dist h x z+(h:Int)*walk z h := by
  unfold dist Bounded.mass
  rw [←Carrier.flat h,←Carrier.add]
  apply mono
  intro i hi
  dsimp only
  have m := tri (x i) (z i) (z 0)
  have a := stroll z i
  have b : mag (z i-z 0)=mag (z 0-z i) := by
    unfold mag; split <;> split <;> omega
  have c := nonneg (h-i) (fun j => mag (z (i+j)-z (i+j+1))) (fun _ _ => nn _)
  have e : walk z h = walk z i + total (h-i) (fun j => mag (z (i+j)-z (i+j+1))) := by
    unfold walk
    conv => lhs; rw [←Nat.add_sub_of_le (show i≤h by omega),splitSum]
  omega

end GridSearch
