import BinaryDual
namespace BinaryPearson
open Coherent CorrelationKernel MarginRaw BlockError Carrier PieceSigns PatternBound PatternBound.Bounded
variable {r s W g J a m q i j n k P L d T b : Nat} {U A B : Int} {x y : Seq}

variable {z e w : Seq} {H : Int}

def marked (H : Int) (z w : Seq) (i : Nat) : Int :=
  if z i ≠ 0 ∧ w i ≠ 0 then H*H else 0

def charge (H : Int) (z y e : Seq) (i : Nat) :=
  mag (y i - 16*H*z i) ≤ H + e i ∧ 0 ≤ e i ∧ -1 ≤ z i ∧ z i ≤ 1

def neighbors (z w : Seq) (i : Nat) :=
  z i ≠ 0 → z (i+1) ≠ 0 → z i + z (i+1) = 0 ∧ (w i=0 ∨ w (i+1)=0)

def localData (H : Int) (z w y e : Seq) (n : Nat) :=
  (∀ j, j<n → charge H z y e j) ∧ (∀ j, j+1<n → neighbors z w j)

theorem binaryNeighbors (bin : bits (n+1) x)
    (p : a=0 ∨ a=1) (sel : ∀ i, i<n → z i=0 ∨ z i=jumpAt x (i+a))
    (w : Seq) (eq : ∀ i, i<n → w i=x (i+2)-x i) (l : j+1<n) :
    neighbors z w j := by
  intro h k
  have u := (sel j (by omega)).resolve_left h
  have v := (sel (j+1) l).resolve_left k
  have i0 := bin j (by omega)
  have i1 := bin (j+1) (by omega)
  have i2 := bin (j+2) (by omega)
  have i3 := bin (j+3) (by omega)
  rw [eq j (by omega),eq _ l]
  unfold jumpAt at u v
  rcases p with p|p <;> subst a
  · change z j=x (j+1)-x j at u
    change z (j+1)=x (j+2)-x (j+1) at v
    omega
  change z j=x (j+2)-x (j+1) at u
  change z (j+1)=x (j+3)-x (j+2) at v
  change _ ∧ (_ ∨ x (j+3)-x (j+1)=0)
  omega

theorem markedBound (H : Int) (z w : Seq) (i : Nat) :
    0 ≤ marked H z w i ∧ marked H z w i ≤ H*H := by
  have h := RampEnergy.sqn H
  unfold marked; split <;> omega

theorem jointBound (h : neighbors z w i) (H : Int) :
    marked H z w i + marked H z w (i+1) ≤ H*H := by
  have p := RampEnergy.sqn H
  unfold marked
  split
  · next u =>
      split
      · next v => have a := (h u.1 v.1).2; have := u.2; have := v.2; omega
      omega
  split <;> omega

theorem highPair {a b : Int} (pos : 0 ≤ H) (p : 14*H ≤ a+b) :
    96*(H*H) ≤ a*a+b*b := by
  have q := Int.mul_self_le_mul_self (show 0≤14*H by omega) p
  rw [show 14*H*(14*H) = 196*(H*H) by
    change _ = 14*14*(H*H); ac_rfl] at q
  have hh := RampEnergy.sqn H
  have t := parallelogram a b
  have := RampEnergy.sqn (b-a)
  omega

theorem insideCost (pos : 0≤H) (h : localData H z w y e (n+1))
    (o : ordered y n) (hj : j+1<n) :
    96 * marked H z w (j+1) ≤ sq e j + sq e (j+1) + sq e (j+2) := by
  have sa := RampEnergy.sqn (e j)
  have sb := RampEnergy.sqn (e (j+1))
  have sc := RampEnergy.sqn (e (j+2))
  unfold marked sq
  split
  · next p =>
      have a := (h.1 j (by omega)).1
      have b := (h.1 (j+1) (by omega)).1
      have c := (h.1 (j+2) (by omega)).1
      have l := h.2 j (by omega)
      have r := h.2 (j+1) (by omega)
      have u := p.1
      have left : z j=0 ∨ z j+z (j+1)=0 := by
        by_cases v : z j=0
        · exact .inl v
        exact .inr (l v u).1
      have right : z (j+2)=0 ∨ z (j+1)+z (j+2)=0 := by
        by_cases v : z (j+2)=0
        · exact .inl v
        exact .inr (r u v).1
      have peak : (y j ≤ y (j+1) ∧ y (j+1) ≤ y (j+2)) ∨
          (y j ≥ y (j+1) ∧ y (j+1) ≥ y (j+2)) := by
        rcases o with o|o
        · exact .inl ⟨o j (by omega),o (j+1) hj⟩
        exact .inr ⟨o j (by omega),o (j+1) hj⟩
      have pad : 14*H ≤ e j+e (j+1) ∨ 14*H ≤ e (j+1)+e (j+2) := by
        have z1 := (h.1 (j+1) (by omega)).2.2
        have t : z (j+1)=1 ∨ z (j+1)= -1 := by omega
        rcases t with t|t <;> rw [t] at left right b
        · have m : z j=0 ∨ z j= -1 := by omega
          have n : z (j+2)=0 ∨ z (j+2)= -1 := by omega
          rcases m with m|m <;> rcases n with n|n <;>
            simp only [m,n,mag,Int.mul_neg,Int.mul_one,Int.mul_zero] at a b c <;> omega
        have m : z j=0 ∨ z j=1 := by omega
        have n : z (j+2)=0 ∨ z (j+2)=1 := by omega
        rcases m with m|m <;> rcases n with n|n <;>
          simp only [m,n,mag,Int.mul_neg,Int.mul_one,Int.mul_zero] at a b c <;> omega
      rcases pad with d|d <;> have := highPair pos d <;> omega
  omega

#print axioms binaryNeighbors
#print axioms insideCost
end BinaryPearson
