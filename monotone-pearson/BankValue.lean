import BankCell
namespace TripleSearch.Frame
open BlockError Coherent CorrelationKernel
open Ledger MarginRaw PatternBound Trace
open Universal


variable {x b : Seq} {i S : Nat} {a : Filter}
def response (b : Seq) (a : Filter) (i : Nat) :=
  total a.size (fun j => a.y j*(2*b (i+j)-1))

theorem answerPage (l : a.size+i≤S) (fits : ∀ j, j<S+S → x j=page S b j) :
    product x (pair S a) (S+S) i=response b a i := by
  have u : product x (pair S a) S i=product x (signal a) S i := by
    apply congrSum;intro j hj;simp [pair,cat,hj]
  rw [splitProduct,u,pair,shiftCat]
  unfold product response
  rw [truncate a.size S _ (by omega),truncate a.size S (fun j => invert (signal a) j * shift x S (i+j)) (by omega)]
  · rw [←Carrier.add]
    apply congrSum;intro j hj
    have r : shift x S (i+j)=flip b (i+j) := by
      rw [shift,fits _ (by omega),page]
      exact congrFun (shiftCat S b (flip b)) (i+j)
    rw [r,fits _ (by omega)]
    simp only [page,cat,show i+j<S by omega,if_true,signal,hj,invert,Trace.flip,
      Int.mul_sub,Int.neg_mul,Int.mul_one,Int.mul_left_comm (a.y j) 2]
    omega
  · intro j hj _
    simp [invert,signal,cat,show ¬j<a.size by omega,zero]
  · intro j hj _
    simp [signal,cat,show ¬j<a.size by omega,zero]

theorem pairAP (l : a.size≤S) : AP (pair S a) (S+S) (2*(a.pieces+1)) := by
  rw [Nat.two_mul]
  exact catAP (signalAP l) (negative (signalAP l))


#print axioms answerPage
#print axioms pairAP
end TripleSearch.Frame
