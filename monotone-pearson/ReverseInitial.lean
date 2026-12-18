import ReverseLaw
namespace TripleSearch.Frame
open BlockError Coherent CorrelationKernel
open Ledger MarginRaw PatternBound Trace
open Universal


structure Bias where
  D : Int
  U : Int
  Q : Int
  L : Int
  A : Int
  pos : 0<Q
  low : 0≤U
  fits : Q+U≤D
  start : A*Q=D*U
  small : 0≤A ∧ 2*A≤D
  step : Q*L=(D*D-U*U)*U
  stays : 0≤L ∧ 4*L≤D*D

def lead (S : Bias) (b : Int) : List Node :=
  [⟨S.D+b*S.Q,S.A*(S.D+b*S.Q)⟩,⟨S.D-b*S.Q,-S.A*(S.D-b*S.Q)⟩]

def Bit (x : Int) := x=1 ∨ x= -1

theorem leadingLaw (S : Bias) (b : Int) (p : Bit b) :
    regular (lead S b) S.D (b*S.U) ∧ weight (lead S b)=2*S.D := by
  have hp := S.pos
  have hu := S.low
  have h := S.fits
  obtain ⟨n,v⟩ := S.small
  have d : 0≤S.D+b*S.Q ∧ 0≤S.D-b*S.Q := by
    rcases p with rfl|rfl <;> simp only [Int.one_mul,Int.neg_mul] <;> omega
  have ok (x r : Int) (u : 0≤x) (l : -S.D≤2*r) (w : 2*r≤S.D) :
      Node.ok ⟨x,r*x⟩ S.D := by
    unfold Node.ok;dsimp only
    rw [←Int.mul_assoc,←Int.neg_mul]
    exact ⟨u,Int.mul_le_mul_of_nonneg_right w u,Int.mul_le_mul_of_nonneg_right l u⟩
  have sum : weight (lead S b)=2*S.D := by simp [weight,lead];omega
  refine ⟨⟨by rw [sum];omega,?_,?_⟩,sum⟩
  · rw [sum];simp only [moment,lead,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,Int.add_zero,Int.mul_add,Int.mul_sub,Int.neg_mul]
    rw [show S.A*(b*S.Q)=b*(S.A*S.Q) by ac_rfl,S.start,
      show b*S.U*(2*S.D)=2*(b*(S.D*S.U)) by ac_rfl]
    omega
  intro x f
  simp only [lead,List.mem_cons,List.not_mem_nil,or_false] at f
  rcases f with rfl|rfl
  · exact ok _ _ d.1 (by omega) (by omega)
  exact ok _ _ d.2 (by omega) (by omega)

#print axioms leadingLaw
end TripleSearch.Frame
