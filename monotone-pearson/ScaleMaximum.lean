import ScalePrice
namespace TripleSearch.Frame
open BlockError Coherent CorrelationKernel
open Ledger MarginRaw PatternBound Trace
open Universal


variable {J m : Nat} {f : Seq} {B : Int}

theorem totalSq (a : Seq) {B : Int} (pos : 0<J)
    (u : ∀ j, j<J → a j*a j≤B) :
    total J a*total J a≤(J:Int)*J*B := by
  have l := cauchy J a
  have e := mono J (sq a) (fun _ => B) u
  rw [Carrier.flat] at e
  rw [Int.mul_assoc]
  exact Int.le_trans l (Int.mul_le_mul_of_nonneg_left e (by omega))

theorem oneException (pos : 0<J)
    (E : Nat → Prop) [DecidablePred E]
    (unique : ∀ i j, i<J → j<J → ¬E i → ¬E j → i=j)
    (prices : ∀ j, j<J → let d : Int := if E j then J else 1
      (d*f j)*(d*f j) ≤ B) :
    total J f*total J f ≤ 4*B := by
  let a := fun j => if E j then f j else 0
  let b := fun j => if E j then 0 else f j
  have u : ∀ j, j<J → ((J:Int)*a j)*(J*a j)≤B := by
    intro j l
    have v := prices j l
    unfold a
    by_cases h : E j
    · simpa [h] using v
    simp only [h,if_false,Int.mul_one,Int.one_mul] at v
    simpa [h] using (Int.le_trans (RampEnergy.sqn _) v)
  have p : total J a*total J a ≤ B := by
    have h := totalSq (fun j => J*a j) pos u
    rw [PatternBound.left,show J*total J a*(J*total J a)=
      (J:Int)*J*(total J a*total J a) by ac_rfl] at h
    exact Int.le_of_mul_le_mul_left h (Int.mul_pos (by omega) (by omega))
  have q (m : Nat) (l : m≤J) :
      total m b=0 ∨ ∃ i, i<m ∧ ¬E i ∧ total m b=f i := by
    induction m with
    | zero => exact .inl rfl
    | succ m ih =>
      rw [total];unfold b at *
      by_cases z : E m
      · rw [if_pos z,Int.add_zero]
        rcases ih (by omega) with e|⟨i,t,n,v⟩
        · exact .inl e
        exact .inr ⟨i,by omega,n,v⟩
      rw [if_neg z]
      rcases ih (by omega) with e|⟨i,t,n,v⟩
      · exact .inr ⟨m,by omega,z,by omega⟩
      have := unique i m (by omega) (by omega) n z;omega
  have r : total J b*total J b ≤ B := by
    rcases q J (by omega) with e|⟨i,t,n,v⟩
    · have := Int.le_trans (RampEnergy.sqn _) p;rw [e];omega
    rw [v];simpa [n] using prices i t
  have c : total J f=total J a+total J b := by
    rw [←Carrier.add];apply congrSum;intro j _
    unfold a b;split <;> omega
  have d := RampEnergy.sqn (total J a-total J b)
  rw [c];simp only [Int.mul_sub,Int.sub_mul,Int.mul_add,Int.add_mul] at d ⊢;omega


#print axioms oneException
end TripleSearch.Frame
