import Placed
namespace Placed
open Alignments

structure Rows (m d : Nat) where
  bits : Fin m → List Bool
  len : ∀ i, (bits i).length=d

variable {m d : Nat}
def step (d : Nat) := 32*(16*d)
def radius (d : Nat) := 8*(16*d)
def center (d : Nat) (p : Pair m m) := offset (step d) p
def close (d k : Nat) (p : Pair m m) := Near (k:Int) (radius d) (center d p)
def both (A B : Rows m d) (p : Pair m m) := (A.bits p.1).zip (B.bits p.2)
def red (A : Rows m d) (k : Nat) (i : Fin m) :=
  row (left m d k i) m d (A.bits i) false
def blue (B : Rows m d) (j : Fin m) :=
  row (right m d j) m d (B.bits j) true
def hitsAt (A B : Rows m d) (k : Nat) := ∃ p : Pair m m, k=center d p ∧
  ∀ ab ∈ both A B p, ¬(ab.1=true ∧ ab.2=true)

theorem bothLen (A B : Rows m d) (p : Pair m m) : (both A B p).length=d := by
  simp [both,A.len,B.len]

theorem spanBound (mp : 0<m) (d : Nat) : 4*radius d ≤ span m d := by
  have h := Nat.le_mul_of_pos_left (32*(16*d)) (Nat.mul_pos mp mp)
  unfold span radius; omega

theorem leftBound (d k : Nat) (i : Fin m) (hk : k≤span m d) :
    span m d≤left m d k i ∧ left m d k i≤3*span m d := by
  have hi : i.val*m*(32*(16*d)) ≤ span m d :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right m (Nat.le_of_lt i.isLt))
  unfold left; omega

theorem rightBound (d : Nat) (i : Fin m) :
    span m d≤right m d i ∧ right m d i≤3*span m d := by
  have p : m≤m*m := Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt i.isLt)
  have hi : i.val*(32*(16*d))≤span m d :=
    Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_of_lt i.isLt) p)
  unfold right; omega

theorem dist (d k : Nat) (p : Pair m m) (hk : k≤span m d) :
    (right m d p.2 : Int)-(left m d k p.1 : Int) = (k:Int)-(center d p:Int) := by
  have r : p.2.val*(32*(16*d))≤span m d :=
    Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_of_lt p.2.isLt)
      (Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt p.2.isLt)))
  unfold right left center offset rank step
  rw [Nat.add_mul]
  omega

theorem pick (mp : 0<m) (dp : 0<d) (k : Nat) :
    ∃ p : Pair m m, ∀ q, close d k q → q=p := by
  by_cases any : ∃ p : Pair m m, close d k p
  · obtain ⟨p,h⟩ := any
    have sep : 2*radius d < step d := by unfold radius step; omega
    exact ⟨p,fun _ hq => unique_near sep hq h⟩
  · exact ⟨(⟨0,mp⟩,⟨0,mp⟩),fun q h => False.elim (any ⟨q,h⟩)⟩

theorem nearAt (d k : Nat) (p : Pair m m) (eq : k=center d p) : close d k p := by
  simp [close,Near,eq]

theorem selected (A B : Rows m d) (k : Nat) (p : Pair m m)
    (uniq : ∀ q, close d k q → q=p) :
    hitsAt A B k ↔ (k:Int)-(center d p:Int)=0 ∧
      ∀ ab ∈ both A B p, ¬(ab.1=true ∧ ab.2=true) := by
  constructor
  · rintro ⟨q,eq,h⟩
    have eqp := uniq q (nearAt d k q eq)
    subst q
    exact ⟨by omega,h⟩
  · rintro ⟨e,h⟩
    exact ⟨p,by omega,h⟩

def apart (d x y : Nat) := x+radius d≤y ∨ y+radius d≤x

theorem farOther (d k : Nat) (p : Pair m m) (hk : k≤span m d)
    (far : ¬ close d k p) : apart d (left m d k p.1) (right m d p.2) := by
  have h := dist d k p hk
  unfold close Near at far
  unfold apart
  omega

theorem redApart (d k : Nat) (i j : Fin m) (hk : k≤span m d) (diff : i≠j) :
    apart d (left m d k i) (left m d k j) := by
  have gap (a b : Fin m) (lt : a.val<b.val) : left m d k a+radius d≤left m d k b := by
    have h := Nat.mul_le_mul_right (32*(16*d)) (Nat.mul_le_mul_right m lt)
    rw [Nat.succ_mul,Nat.add_mul] at h
    have u := Nat.le_mul_of_pos_left (32*(16*d)) (Nat.zero_lt_of_lt i.isLt)
    unfold left radius
    omega
  have h : i.val≠j.val := fun e => diff (Fin.ext e)
  rcases Nat.lt_or_gt_of_ne h with lo|hi
  · exact Or.inl (gap i j lo)
  · exact Or.inr (gap j i hi)

theorem blueApart (d : Nat) (i j : Fin m) (diff : i≠j) :
    apart d (right m d i) (right m d j) := by
  have gap (a b : Fin m) (lt : a.val<b.val) : right m d b+radius d≤right m d a := by
    have h := Nat.mul_le_mul_right (32*(16*d)) lt
    rw [Nat.succ_mul] at h
    have v := (rightBound d b).1
    have u := Nat.le_mul_of_pos_left (32*(16*d)) (Nat.mul_pos
      (Nat.zero_lt_of_lt i.isLt) (Nat.zero_lt_of_lt i.isLt))
    unfold right at v
    unfold right radius
    unfold span at *
    omega
  have h : i.val≠j.val := fun e => diff (Fin.ext e)
  rcases Nat.lt_or_gt_of_ne h with lo|hi
  · exact Or.inr (gap i j lo)
  · exact Or.inl (gap j i hi)

#print axioms selected
#print axioms farOther
#print axioms pick
end Placed
