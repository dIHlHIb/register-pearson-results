import ReversePair
namespace TripleSearch.Frame
open BlockError Coherent CorrelationKernel
open Ledger MarginRaw PatternBound Trace
open Universal


def branch (D a : Int) := 2*D*(D*D-a*a)

theorem nodeBills (D a k L : Int) (p : Node) :
    let x := updateNode D a k L p
    let y := rightNode D a k L p
    x.w+y.w=branch D a*p.w+2*D*k*(p.v-a*p.w) ∧
    x.v+y.v=2*D*k*L*p.w ∧
    x.w-y.w=2*((D*D-a*a)*((a+k)*p.w)+(D*D-a*a-a*k)*(p.v-a*p.w)) := by
  dsimp only [rightNode,updateNode,Node.reflect,branch]
  have twice (z : Int) : 2*z=z+z := by omega
  simp only [twice,Int.add_mul,Int.sub_mul,Int.mul_add,Int.mul_sub,Int.neg_mul,Int.mul_neg,
    Int.neg_neg,Int.mul_assoc]
  simp only [Int.mul_left_comm,Int.mul_comm,Int.mul_assoc]
  omega

def weight (l : List Node) := (l.map Node.w).sum
def moment (l : List Node) := (l.map Node.v).sum

def advance (D a k L : Int) : List Node → List Node
  | [] => []
  | p::l => updateNode D a k L p :: rightNode D a k L p :: advance D a k L l

def side (D a k L : Int) : List Node → Int
  | [] => 0
  | p::l => (updateNode D a k L p).w-(rightNode D a k L p).w + side D a k L l

theorem allBills (D a k L : Int) (l : List Node) :
    let r := advance D a k L l
    weight r=branch D a*weight l+2*D*k*(moment l-a*weight l) ∧
    moment r=2*D*k*L*weight l ∧
    side D a k L l=2*((D*D-a*a)*((a+k)*weight l)+(D*D-a*a-a*k)*(moment l-a*weight l)) := by
  induction l with
  | nil => simp [weight,moment,advance,side]
  | cons p l ih =>
    obtain ⟨u,v,w⟩ := nodeBills D a k L p
    obtain ⟨x,y,z⟩ := ih
    dsimp only
    unfold weight moment at *
    simp only [advance,side,List.map_cons,List.sum_cons,x,y,z]
    simp only [Int.mul_add,Int.mul_sub] at *
    omega

#print axioms nodeBills
#print axioms allBills
end TripleSearch.Frame
