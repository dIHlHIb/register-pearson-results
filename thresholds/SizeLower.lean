import Flow
import Bands
namespace GridCost
variable {w : Nat} [NeZero w] {s : List (Gate w)} {g : Gate w}
variable {A B t i j k a b u v : Nat}

theorem before (h : Safe s A B) (bb : 2≤B) (ab : A≤B) (l : s.length≤A) :
    total (rangeSize A B) (s.length+1) ≤ size s + mass s A B := by
  induction s with
  | nil => rw [sizeEmpty];simp [total,rangeSize]
  | cons g s ih =>
    rw [List.length_cons] at l
    have p := safePrev h (by rw [List.length_cons];omega)
    specialize ih p (by omega)
    have c := byStep (s:=s) g l (by omega : s.length+1≤B)
    have d := usedLower h (by rw [List.length_cons];omega)
    rw [size,List.length_cons,total]
    unfold rangeSize at *
    simp only [List.length_cons] at *
    omega

theorem after (h : Safe s A B) (ab : A≤B) (l : A≤s.length) (u : s.length+2≤A+B) :
    total (rangeSize A B) (s.length+1) + (A+1-w) ≤
      size s + mass s A B + cnt s.length (ends (Edge s A B)) := by
  induction s with
  | nil =>
    have := before h (by omega) ab (by simp)
    have := width h (by omega)
    simp only [List.length_nil] at *;omega
  | cons g s ih =>
    by_cases z : (g::s).length=A
    · have := before h (by omega) ab (by omega)
      have := width h (by omega)
      omega
    simp only [List.length_cons] at l u z
    have p := safePrev h (by rw [List.length_cons];omega)
    specialize ih p (by omega) (by omega)
    have c := sharpFlow g s A B
    have d := usedLower h (by rw [List.length_cons];omega)
    rw [size,List.length_cons,total]
    simp only [rangeSize,List.length_cons] at *
    omega

theorem countMass (s : List (Gate w)) (A B : Nat) :
    cnt s.length (ends (Edge s A B)) ≤ mass s A B := by
  have := sumLE (P:=ends (Edge s A B)) (Q:=Edge s A B)
    (n:=s.length) (fun _ _ e => e.1)
  unfold mass;omega

theorem positive (h : Safe s A B) (u : s.length+2≤A+B) :
    total (rangeSize A B) (s.length+1) + min 1 (mass s A B) ≤
      size s + mass s A B + cnt s.length (ends (Edge s A B)) := by
  induction s with
  | nil => rw [sizeEmpty];simp [total,rangeSize];omega
  | cons g s ih =>
    have p := safePrev h u
    rw [List.length_cons] at u
    specialize ih p (by omega)
    have c := sharpFlow g s A B
    have d := usedLower h (by rw [List.length_cons];omega)
    have := countMass s A B
    rw [size,List.length_cons,total]
    simp only [rangeSize,List.length_cons] at *
    omega

theorem sizeLower (ok : Solves s A B) (ab : A≤B) (u : 2≤A) (n : s.length+2=A+B) :
    A*B+(A-w) ≤ size s := by
  have h := after (safeLast ok) ab (by omega) (by omega)
  rw [area n u (by omega)] at h
  have extra := positive (safeLast ok) (by omega)
  rw [area n u (by omega)] at extra
  have := countMass s A B
  have r := massMax s (A:=A) (B:=B) (by omega)
  have small : cnt s.length (ends (Edge s A B)) ≤ 1 := by
    apply embed (fun _ => 0) (fun _ _ _ => Nat.zero_lt_succ _)
    have uniq (i j) (a : ends (Edge s A B) i) (b : ends (Edge s A B) j)
        (lt : i<j) : False := by
      have := a.1.1;have := b.1.2.1
      have eq : i+1=j := by omega
      exact a.2 (eq.symm ▸ b.1)
    intro i j _ _ a b _
    have x : ¬i<j := uniq i j a b
    have y : ¬j<i := uniq j i b a
    omega
  omega

#print axioms sizeLower

end GridCost
