import TraceFeedback
namespace TripleSearch.Trace
open BlockError Coherent CorrelationKernel

open MarginRaw Ledger

def diff (f : Seq) (i : Nat) := f (i+1)-f i

/-- Both coefficients and both input columns are local to a boundary. -/
theorem curvature (x y : Seq) (n i : Nat) (a d : Int)
    (aff : ∀ j, j<n+1 → y j=a+j*d) :
    diff (diff (product x y (n+1))) i=
      y n*x (i+n+2)-(y n+d)*x (i+n+1)+(d-y 0)*x (i+1)+y 0*x i := by
  unfold diff
  rw [nextDiff x y n (i+1) a d aff,nextDiff x y n i a d aff]
  have s := congrArg (fun r => d*r) (PatternBound.slide n (i+1) x)
  dsimp only at s
  simp only [shift,Int.mul_sub] at s
  simp only [Int.add_mul,Int.sub_mul]
  rw [show i+1+1+n=i+n+2 by omega,show i+n+1=i+1+n by omega]
  unfold shift at s
  omega

theorem constantStep (n i : Nat) (x : Seq) (a : Int) :
    diff (product x (fun _ => a) n) i=a*(x (i+n)-x i) := by
  have t := PatternBound.slide n i x
  unfold shift at t
  simp only [diff,product,PatternBound.left,←Int.mul_sub]
  rw [show total n (fun j => x (i+1+j))-total n (fun j => x (i+j))=x (i+n)-x i by omega]

theorem fixedCount (x : Seq) (W i : Nat)
    (e : total W (shift x (i+1))=total W (shift x i)) :
    x (i+W)=x i := by
  have := PatternBound.slide W i x
  omega

/-- One signed column. The bit for the reference value determines its sign. -/
theorem flipColumn (a b u : Int) (ha : a=0 ∨ a=1) (hb : b=0 ∨ b=1) :
    let c := if a=b then (0:Int) else 1
    let v := if a=0 then u else -u
    (c=0 ∨ c=1) ∧ 2*(v*c)=u*(2*b-1)-u*(2*a-1) := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
    simp <;> omega

def blocks (n : Nat) : List Int → Seq
  | [] => zero
  | a::as => cat n (fun _ => a) (blocks n as)

def slope (x : Seq) (n i : Nat) : List Int → Int
  | [] => 0
  | a::as => a*(x (i+n)-x i)+slope (shift x n) n i as

theorem stepList (x : Seq) (n i : Nat) (as : List Int) :
    diff (product x (blocks n as) (as.length*n)) i=slope x n i as := by
  induction as generalizing x with
  | nil => simp [diff,product,total,slope]
  | cons a as ih =>
    have first (t : Nat) : product x (blocks n (a::as)) n t=product x (fun _ => a) n t := by
      apply congrSum;intro j hj;simp [blocks,cat,hj]
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm _ n,diff,splitProduct,splitProduct,
      first,first,blocks,shiftCat,slope,←constantStep,←ih]
    unfold diff
    omega

theorem blockAP (n : Nat) (as : List Int) :
    AP (blocks n as) (as.length*n) as.length := by
  induction as with
  | nil => simp only [List.length_nil,Nat.zero_mul];exact .nil _
  | cons a as ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm _ n,Nat.add_comm _ 1]
    exact catAP (.atom a 0 (by intros; simp)) ih

#print axioms curvature
#print axioms constantStep
#print axioms fixedCount
#print axioms flipColumn
#print axioms stepList
#print axioms blockAP
end TripleSearch.Trace
