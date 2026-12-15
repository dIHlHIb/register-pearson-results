import BinaryYoung
import BoxCertificate

namespace GridSearch
open Coherent CorrelationKernel MarginRaw BlockError Carrier PieceSigns PatternBound PatternBound.Bounded
variable {x y u v a b : Seq} {n i j k w h t e : Nat}

def integ (f : Seq) : Seq := fun j => total (j+1) f

def l1 : Nat → Seq → Nat
  | 0, _ => 0
  | m+1,f => l1 m f + (f m).natAbs

theorem asSum (x y : Seq) (n : Nat) :
    conv x y n = total (n+1) (fun j => x j*y (n-j)) := by
  induction n generalizing x with
  | zero => simp [conv,total]
  | succ n ih =>
    rw [conv,ih,show n+1+1=1+(n+1) by omega]
    rw [splitSum 1]
    simp [total,Nat.add_comm]

theorem flip (x y : Seq) (n : Nat) : conv x y n = conv y x n := by
  rw [asSum,asSum,mirror]
  apply congrSum
  intro i hi
  simp [show n-(n-i)=i by omega,Int.mul_comm]

theorem undo (x : Seq) (n : Nat) : integ (d x) n = x n := by
  induction n with
  | zero => simp [integ,d,total,prev]
  | succ n ih =>
    change integ (d x) n+d x (n+1)=_
    rw [ih,d,prev]; omega

theorem derive (x : Seq) : d (integ x)=x := by
  funext i
  cases i with
  | zero => simp [d,integ,prev,total]
  | succ n =>
    rw [d,prev]
    change total (n+1) x+x (n+1)-total (n+1) x=_
    omega

theorem integRight (x y : Seq) (n : Nat) :
    integ (conv x y) n = conv x (integ y) n := by
  have p := undo (conv x (integ y)) n
  rwa [d_conv_right,derive] at p

theorem magnitude (n : Nat) (f : Seq) : (total n f).natAbs ≤ l1 n f := by
  induction n with
  | zero => simp [l1,total]
  | succ n ih =>
    rw [total,l1]
    exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_right ih _)

theorem bounded (n : Nat) (x y : Seq) (B : Nat)
    (bound : ∀ j, j<n → (y j).natAbs ≤ B) :
    l1 n (fun j => x j*y j) ≤ l1 n x*B := by
  induction n with
  | zero => simp [l1]
  | succ n ih =>
    rw [l1,l1,Int.natAbs_mul,Nat.add_mul]
    exact Nat.add_le_add (ih (fun j hj => bound j (by omega)))
      (Nat.mul_le_mul_left _ (bound n (by omega)))

theorem drift (n : Nat) (x y v : Seq) (B : Nat)
    (bound : ∀ j, j≤n → (integ y j-integ v j).natAbs ≤ B) :
    (integ (conv x y) n - integ (conv x v) n).natAbs ≤ l1 (n+1) x*B := by
  rw [integRight,integRight,asSum,asSum,←Carrier.sub]
  simp only [←Int.mul_sub]
  exact Nat.le_trans (magnitude _ _) (bounded _ x
    (fun j => integ y (n-j)-integ v (n-j)) B (fun j _ => bound _ (by omega)))

/-- Replacing both inputs by packets is charged only once per argument. -/
theorem packet (n : Nat) (x y u v : Seq) (A B U V : Nat)
    (l : l1 (n+1) u ≤ U) (r : l1 (n+1) y ≤ V)
    (f : ∀ j, j≤n → (integ x j-integ u j).natAbs ≤ A)
    (g : ∀ j, j≤n → (integ y j-integ v j).natAbs ≤ B) :
    (integ (conv x y) n - integ (conv u v) n).natAbs ≤ V*A + U*B := by
  have p := Nat.le_trans (drift n y x u A f) (Nat.mul_le_mul_right A r)
  have q := Nat.le_trans (drift n u y v B g) (Nat.mul_le_mul_right B l)
  rw [show conv y x=conv x y by funext j; exact flip _ _ _,
      show conv y u=conv u y by funext j; exact flip _ _ _] at p
  omega

/-- A route with child bits b,c and parent sum t-p acquires relative
    coordinate b+c-2p. Outside the two parent diagonals nothing can enter. -/
theorem routes (r t b c e : Nat) (bb : b≤1) (cc : c≤1) (ee : e≤1) :
    let z := 2*r+b+c
    let q := 2*t+e
    (r+1<t → z+1<q) ∧ (t<r → q<z) ∧
      (z≤q → q≤z+1 → r=t ∨ r+1=t) := by
  dsimp; omega

theorem diagonals {i j x y t q h : Nat}
    (a : i*h≤x) (b : x<(i+1)*h) (c : j*h≤y) (d : y<(j+1)*h)
    (e : t*h≤q) (f : q<(t+1)*h) :
    (i+j+1<t → x+y≤q) ∧ (t<i+j → q<x+y) := by
  simp only [Nat.add_mul,Nat.one_mul] at b d f
  constructor
  · intro l
    have := Nat.mul_le_mul_right h l
    simp only [Nat.succ_mul,Nat.add_mul,Nat.one_mul] at this
    omega
  · intro l
    have := Nat.mul_le_mul_right h l
    simp only [Nat.succ_mul,Nat.add_mul,Nat.one_mul] at this
    omega

open BoxCertificate

theorem estimatePrefix {u₀ start depth m A B U V D tail : Nat} {s : State} {a₀ : Int}
    (l : l1 (n+1) u ≤ U) (r : l1 (n+1) y ≤ V)
    (f : ∀ j, j≤n → (integ x j-integ u j).natAbs ≤ A)
    (g : ∀ j, j≤n → (integ y j-integ v j).natAbs ≤ B)
    (path : Path u₀ start depth s m a₀)
    (pending : (integ (conv u v) n-a₀).natAbs≤tail)
    (budget : 32*(depth*depth*u₀)≤D) (cost : 2*(V*A+U*B)≤D)
    (stop : tail=0 ∨ (tail≤5*m ∧ 20*s.hi≤D)) :
    (integ (conv x y) n-s.readout).natAbs≤D := by
  have := packet n x y u v A B U V l r f g
  exact leaf path (by omega) budget cost stop

#print axioms packet
#print axioms routes
#print axioms diagonals
#print axioms estimatePrefix

end GridSearch
