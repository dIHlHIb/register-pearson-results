import UniversalCommon
namespace TripleSearch.Frame
open BlockError Coherent CorrelationKernel
open Ledger MarginRaw PatternBound Trace
open Universal


/-- Given any finite conditional distribution with a common denominator,
    round to a prescribed number of trials and pay no loss in mean score.
    The exceptional symbol can receive all of the remainder. -/
def copies (a : Seq) (q : Int) : Seq := fun i => a i / q
def returned (a : Seq) (q : Int) : Seq := fun i => a i % q

def allocate (a : Seq) (q : Int) (d j : Nat) (N : Int) : Seq :=
  fun i => a i/q + if i=j then N-total d (copies a q) else 0

theorem deltaSum (c : Int) {d j : Nat} (l : j<d) :
    total d (fun i => if i=j then c else 0)=c := by
  induction d with
  | zero => omega
  | succ d ih =>
    rw [total]
    by_cases h : d=j
    · rw [if_pos h]
      have z : total d (fun i => if i=j then c else 0)=0 := by
        apply zeros;intro i p;rw [if_neg (by omega)]
      rw [z];omega
    rw [if_neg h,ih (by omega)];omega

theorem divisionSum (a : Seq) (d : Nat) (q : Int) :
    q*total d (copies a q)+total d (returned a q)=total d a := by
  rw [←PatternBound.left,←Carrier.add]
  apply congrSum;intro i _
  exact Int.ediv_add_emod _ _

theorem roundUp {d j : Nat} {q N : Int} (a v : Seq) (p : 0<q)
    (l : j<d) (top : ∀ i, i<d → v i≤v j)
    (ok : ∀ i, i<d → 0≤a i) (budget : total d a=q*N) :
    let b := allocate a q d j N
    (∀ i, i<d → 0≤b i) ∧ total d b=N ∧
    Universal.inner a v d≤q*Universal.inner b v d ∧
    total d (fun i => mag (q*b i-a i))≤2*(d:Int)*q := by
  intro b
  let r := N-total d (copies a q)
  have z : total d (returned a q)=q*r := by
    unfold r;rw [Int.mul_sub]
    have := divisionSum a d q;omega
  have u (i) : 0≤returned a q i := Int.emod_nonneg _ (by omega)
  have s := nonneg d _ (fun i _ => u i)
  rw [z] at s
  have r0 : 0≤r := Int.le_of_mul_le_mul_left (by rw [Int.mul_zero];exact s) p
  have g (i) : b i=copies a q i+(if i=j then r else 0) := rfl
  have fee : q*r≤d*q := by
    rw [←z,←Carrier.flat]
    apply mono;intro i _
    exact Int.le_of_lt (Int.emod_lt_of_pos _ p)
  refine ⟨?_,?_,?_,?_⟩
  · intro i t;rw [g];have m : 0≤copies a q i := Int.ediv_nonneg (ok i t) (by omega)
    split <;> omega
  · simp only [show b=(fun i => copies a q i+(if i=j then r else 0)) by rfl,
      Carrier.add,deltaSum r l];unfold r;omega
  · have aux : Universal.inner a v d=q*Universal.inner (copies a q) v d+
        Universal.inner (returned a q) v d := by
      unfold Universal.inner
      rw [←PatternBound.left,←Carrier.add];apply congrSum;intro i _
      rw [←Int.mul_assoc,←Int.add_mul];exact congrArg (fun z => z*v i) (Int.ediv_add_emod _ _).symm
    have plus : Universal.inner b v d=Universal.inner (copies a q) v d+r*v j := by
      unfold Universal.inner
      rw [←deltaSum (r*v j) l,←Carrier.add]
      apply congrSum;intro i _
      rw [g,Int.add_mul];split <;> simp_all only [Int.zero_mul]
    have less : Universal.inner (returned a q) v d ≤ q*r*v j := by
      rw [←z,←Carrier.factor]
      apply mono;intro i t
      exact Int.mul_le_mul_of_nonneg_left (top i t) (u i)
    rw [aux,plus,Int.mul_add,←Int.mul_assoc q r];omega
  have f := mono d (fun i => mag (q*b i-a i))
    (fun i => returned a q i+if i=j then q*r else 0) (by
      intro i _
      have m : q*copies a q i+returned a q i=a i := Int.ediv_add_emod _ _
      have := u i
      dsimp only
      rw [g,Int.mul_add]
      unfold mag;split <;> split <;> simp only [Int.mul_zero] at * <;> omega)
  rw [Carrier.add,deltaSum _ l,z] at f
  rw [Int.mul_assoc];omega


#print axioms roundUp
end TripleSearch.Frame
