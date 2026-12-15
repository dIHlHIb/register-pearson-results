import WeightMixed
namespace RegisterLimit.Weighted
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero cancel)
open Slope (mul mul_add delta delta_eq delta_spec)
variable {G : Type} [Group G] {g h x : G} {F Q : G → Bool} {j k m n w b r : Nat}

variable {t N D : Nat}

/-- Covers nine out of twelve residues, including every binary alphabet
    with at least four symbols. -/
abbrev ThirdRange (N : Nat) :=
  N%12≠4 ∧ N%12≠5 ∧ N%12≠8

def tax (N : Nat) := if N=6 ∨ N=7 then 1 else N/4-N/6

theorem thirdPrice (valid : ThirdRange N) :
    ∀ i, N/4+3*(tax N)≤gapAt N 2 i+(tax N)*i := by
  intro i
  unfold ThirdRange at valid
  by_cases l : 7≤i
  · have := Nat.mul_le_mul_left (tax N) l
    have : N/4≤4*tax N := by unfold tax;split <;> omega
    omega
  have v : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega
  unfold tax
  rcases v with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [gapAt,ranks,Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.max_def] <;> simp <;> split <;> omega

theorem thirdLaw (valid : ThirdRange N) (rows : 3*t=2^b+1) :
    LaneWorks [b,1] t N D ↔ (N/4)*t≤2*D := by
  have pos : 0<2^b := Nat.pow_pos (by decide)
  constructor
  · intro a
    have v := flagLower (thirdPrice valid) a
    have e : 2^b-1+2=3*t := by omega
    rw [e,Nat.mul_add,Nat.mul_comm (tax N) (3*t),Nat.mul_comm t (N/4),
      ←Nat.mul_assoc t 3,Nat.mul_comm t 3] at v
    omega
  intro cost
  exact flagLanes (r:=1) (h:=N/4+1) (B:=N/4) (c:=3) (u:=2)
    (by omega) (by decide) (by omega) (by decide) (by omega) (by omega) (by omega) cost

theorem oddRows (j : Nat) : 3*((2^(2*j+1)+1)/3)=2^(2*j+1)+1 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show 2*(j+1)+1=2*j+1+2 by omega,Nat.pow_add]
    omega

theorem binaryThird (r : Nat) : ThirdRange (2^r-1) := by
  have pos (i : Nat) : 0<2^i := Nat.pow_pos (by decide)
  cases r with
  | zero => decide
  | succ r =>
    cases r with
    | zero => decide
    | succ r =>
      have u : 2^(r+1+1)%12=4 ∨ 2^(r+1+1)%12=8 := by
        induction r with
        | zero => decide
        | succ r ih =>
          rw [Nat.pow_succ,Nat.mul_mod]
          rcases ih with h|h <;> rw [h] <;> decide
      unfold ThirdRange
      have := pos (r+1+1);omega

theorem oddBinary (j k D : Nat) :
    LaneWorks [2*j+1,1] ((2^(2*j+1)+1)/3) (2^k-1) D ↔
    (2^k-1)/4*((2^(2*j+1)+1)/3)≤2*D :=
  thirdLaw (binaryThird k) (oddRows j)

theorem nineOne : LaneWorks [9,1] 171 255 D ↔ 5387≤D := by
  rw [thirdLaw (by decide) (by decide)]
  omega

#print axioms thirdPrice
#print axioms thirdLaw
#print axioms oddBinary
#print axioms nineOne

end RegisterLimit.Weighted
