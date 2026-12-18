import ReverseInitial
namespace TripleSearch.Frame
open BlockError Coherent CorrelationKernel
open Ledger MarginRaw PatternBound Trace
open Universal


def stepUp (S : Bias) (a b : Int) (l : List Node) :=
  advance S.D (a*S.U) (b*S.Q) S.L l

theorem updateLaw (S : Bias) (a b : Int) (s : Bit a) (t : Bit b)
    (l : List Node) (u : regular l S.D (a*S.U)) :
    let r := stepUp S a b l
    regular r S.D (b*S.U) ∧ weight r=branch S.D S.U*weight l ∧
      S.D*side S.D (a*S.U) (b*S.Q) S.L l=(a*S.U+b*S.Q)*weight r := by
  have h := S.pos
  have k := S.low
  have q := S.fits
  have m : a*S.U*(a*S.U)=S.U*S.U := by
    rcases s with rfl|rfl <;> simp [Int.neg_mul,Int.mul_neg]
  have w : branch S.D (a*S.U)=branch S.D S.U := by unfold branch;rw [m]
  rw [←w]
  apply advanceLaw _ _ _ _ _ _ u (by omega) _ _ _ _ S.stays.2 S.stays.1
  · rw [m,Int.mul_assoc,S.step];ac_rfl
  all_goals rcases s with rfl|rfl <;> rcases t with rfl|rfl <;>
    simp only [Int.one_mul,Int.neg_mul] <;> omega

/-- Input lists are in reverse chronological order. -/
def history (S : Bias) : List Int → List Node
  | [] => []
  | [b] => lead S b
  | b::a::l => stepUp S a b (history S (a::l))

theorem historyLaw (S : Bias) (b : Int) (t : Bit b) (l : List Int) (p : ∀ a∈l, Bit a) :
    regular (history S (b::l)) S.D (b*S.U) ∧
    weight (history S (b::l))=branch S.D S.U^l.length*(2*S.D) := by
  induction l generalizing b with
  | nil => simpa only [history,List.length_nil,Int.pow_zero,Int.one_mul] using leadingLaw S b t
  | cons a l ih =>
    have z := p a (by simp)
    obtain ⟨h,k⟩ := ih a z (fun _ m => p _ (by simp [m]))
    obtain ⟨r,s,_⟩ := updateLaw S a b z t _ h
    rw [history]
    exact ⟨r,by rw [s,k,List.length_cons,Int.pow_succ];ac_rfl⟩

#print axioms updateLaw
#print axioms historyLaw
end TripleSearch.Frame
