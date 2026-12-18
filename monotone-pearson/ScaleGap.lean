import ScaleMaximum
namespace TripleSearch.Frame
open BlockError Coherent CorrelationKernel
open Ledger MarginRaw PatternBound Trace
open Universal


variable {h m J : Nat}

def Spaced (h : Nat → Nat) (J : Nat) :=
  ∀ i j, i<j → j<J → J*J*(J*J*h i)≤h j

theorem unitFactor (m h : Nat) : Factor m h 1 := by
  unfold Factor;split <;> omega

theorem closeScale (p : 0<J) (a : ¬Factor m h J) :
    h<J*J*m ∧ m<J*J*h := by
  have l (n : Nat) : n≤J*J*n := by
    have u := Nat.mul_le_mul_right n (Nat.mul_pos p p)
    omega
  have := l h;have := l m
  unfold Factor at a
  by_cases k : h=m
  · subst h;rw [if_pos (by omega)] at a
    simp only [←Int.natCast_mul,Int.ofNat_le] at a;omega
  split at a <;> simp only [←Int.natCast_mul,Int.ofNat_le] at a <;> omega

theorem solo {h : Nat → Nat} (p : 0<J) (s : Spaced h J) (m : Nat) :
    ∀ i j, i<J → j<J → ¬Factor m (h i) J → ¬Factor m (h j) J → i=j := by
  have w (i j : Nat) (u : i<j) (l : j<J)
      (a : ¬Factor m (h i) J) (b : ¬Factor m (h j) J) : False := by
    have r := (closeScale p b).1
    have g := Nat.mul_le_mul_left (J*J) (Nat.le_of_lt (closeScale p a).2)
    have := s i j u l;omega
  intro i j k v a b
  by_cases x : i<j
  · exact (w _ _ x v a b).elim
  by_cases y : j<i
  · exact (w _ _ y k b a).elim
  omega

structure Scales (J : Nat) where
  h : Nat → Nat
  weight : Seq
  P : Int
  C : Int
  cutoff : Nat
  enough : 0<J
  order : Spaced h J
  whole : ∀ i, i<J → weight i*h i=P
  nonneg : 0≤P
  fits : ∀ i, i<J → h i≤cutoff

def Bounds (S : Scales J) (w : Seq) :=
  ∀ j, j<J → ∃ R, 0≤R ∧ R*R≤(S.h j:Int)*(S.C*S.C) ∧ Prefixes w (S.h j) R


#print axioms solo
end TripleSearch.Frame
