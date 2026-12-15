import UniversalWord
namespace TripleSearch.Universal
open BlockError Coherent CorrelationKernel MarginRaw PatternBound Trace

def bitAt (w : Nat) : Seq
  | 0 => if w%2=1 then 1 else 0
  | j+1 => bitAt (w/2) j

def book (N : Nat) : Seq := fun i => bitAt (i/N) (i%N)

theorem bitBool (w j : Nat) : bitAt w j=0 ∨ bitAt w j=1 := by
  induction j generalizing w with
  | zero => rw [bitAt];split <;> omega
  | succ j ih => exact ih (w/2)

theorem encode (b : Seq) (sb : signs b) (N : Nat) :
    ∃ w : Nat, w<2^N ∧ ∀ i, i<N → 2*bitAt w i-1=b i := by
  induction N generalizing b with
  | zero => exact ⟨0,by decide,by intros;omega⟩
  | succ N ih =>
    obtain ⟨w,hw,ok⟩ := ih (shift b 1) (fun i => sb (1+i))
    let e : Nat := if b 0=1 then 1 else 0
    have e0 : e≤1 := by unfold e;split <;> omega
    refine ⟨2*w+e,by rw [Nat.pow_succ];omega,?_⟩
    intro i hi
    cases i with
    | zero =>
      rw [bitAt,show (2*w+e)%2=e by omega]
      unfold e
      rcases sb 0 with h|h <;> simp [h]
    | succ i =>
      rw [bitAt,show (2*w+e)/2=w by omega,ok i (by omega),shift,Nat.add_comm 1]

theorem dictionary (N : Nat) (np : 0<N) (b : Seq) (sb : signs b) :
    ∃ q, q+N≤N*2^N ∧ ∀ i, i<N → 2*book N (q+i)-1=b i := by
  obtain ⟨w,l,r⟩ := encode b sb N
  refine ⟨N*w,?_,?_⟩
  · rw [←Nat.mul_succ]
    exact Nat.mul_le_mul_left N l
  intro i hi
  rw [book,Nat.add_comm,Nat.add_mul_div_left _ _ np,Nat.div_eq_of_lt hi,Nat.zero_add,
    Nat.add_mod,Nat.mul_mod_right,Nat.add_zero,Nat.mod_mod,Nat.mod_eq_of_lt hi,r i hi]

#print axioms bitBool
#print axioms encode
#print axioms dictionary
end TripleSearch.Universal
