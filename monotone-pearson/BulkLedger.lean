import BulkDecode
namespace TripleSearch

namespace Ledger
open CorrelationKernel BlockError Coherent MarginRaw

/-- A disjoint partition into affine pieces, counting empty pieces as
well when convenient for upper bounds. -/
inductive AP : Seq → Nat → Nat → Prop
| nil (x : Seq) : AP x 0 0
| atom {x : Seq} {n : Nat} (a b : Int) (eq : ∀ i, i<n → x i=a+i*b) : AP x n 1
| join {x : Seq} {n m k l : Nat} :
    AP x n k → AP (shift x n) m l → AP x (n+m) (k+l)

variable {x y : Seq} {n m k d a b p : Nat}

theorem changeAP (ap : AP x n k) (same : ∀ i, i<n → x i=y i) : AP y n k := by
  induction ap generalizing y with
  | nil => exact .nil _
  | atom u v h => exact .atom u v fun i hi => (same i hi).symm.trans (h i hi)
  | join _ _ l r =>
    apply AP.join (l (fun i hi => same i (by omega)))
    exact r (fun i hi => same _ (by omega))

def cat (n : Nat) (x y : Seq) : Seq := fun i => if i<n then x i else y (i-n)
def zero : Seq := fun _ => 0
def pad (n : Nat) (x : Seq) := cat n zero x

theorem shiftCat (n : Nat) (x y : Seq) : shift (cat n x y) n=y := by
  funext i; unfold shift cat; rw [if_neg (by omega),show n+i-n=i by omega]

theorem catAP (l : AP x n k) (r : AP y m d) : AP (cat n x y) (n+m) (k+d) := by
  apply AP.join
  · exact changeAP l (by intro i hi; simp [cat,hi])
  · rwa [shiftCat]

theorem addPad (a b : Nat) (y : Seq) : pad a (pad b y)=pad (a+b) y := by
  funext i
  unfold pad cat
  split <;> split <;> try split
  all_goals first | rfl | omega | rw [Nat.sub_sub]

theorem padCat (n m : Nat) (x y : Seq) :
    pad n (cat m x y)=cat (n+m) (pad n x) y := by
  funext i
  unfold pad cat
  split <;> split <;> try split
  all_goals first | rfl | omega | rw [Nat.sub_sub]

theorem zeroAP (n : Nat) : AP zero n 1 :=
  .atom 0 0 (by intros; simp [zero])

def loop (p : Nat) (f : Seq) : Seq := fun j => f (j%p)

theorem loopSum (n p : Nat) (f : Seq) (_pos : 0<p) :
    total (n*p) (loop p f) = (n:Int)*total p f := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [Nat.succ_mul,splitSum,ih]
    have h : total p (fun j => loop p f (n*p+j))=total p f := by
      apply congrSum; intro j hj
      simp [loop,Nat.add_mod,Nat.mod_eq_of_lt hj]
    rw [h,Int.natCast_succ,Int.add_mul,Int.one_mul]

theorem loopAP (n : Nat) (h : AP x p k) (_pos : 0<p) :
    AP (loop p x) (n*p) (n*k) := by
  induction n with
  | zero => simpa using AP.nil (loop p x)
  | succ n ih =>
    rw [Nat.succ_mul,Nat.succ_mul]
    apply AP.join ih
    apply changeAP h
    intro i hi
    simp [shift,loop,Nat.add_mod,Nat.mod_eq_of_lt hi]

theorem loopBill (n : Nat) (h : AP x p k) (pos : 0<p) :
    AP (loop p x) (n*p) (if p=1 then 1 else n*k) := by
  split
  · subst p
    exact .atom (x 0) 0 (by intro i _; simp [loop,show i%1=0 by omega])
  · exact loopAP n h pos

structure Ramp where
  len : Nat
  start : Int
  step : Int
  deriving Repr

def length : List Ramp → Nat
  | [] => 0
  | r::rs => r.len+length rs

def body : List Ramp → Seq
  | [] => zero
  | r::rs => cat r.len (fun i => r.start+i*r.step) (body rs)

theorem bodyAP (rs : List Ramp) : AP (body rs) (length rs) rs.length := by
  induction rs with
  | nil => exact .nil _
  | cons r rs ih =>
    rw [length,body,List.length_cons,Nat.add_comm rs.length]
    exact catAP (.atom r.start r.step (by intros; rfl)) ih

theorem totalCat (a b : Nat) (x y : Seq) :
    total (a+b) (cat a x y)=total a x+total b y := by
  rw [splitSum]
  change total a _+total b (shift (cat a x y) a)=_
  rw [shiftCat,congrSum a _ x (by intro i hi; simp [cat,hi])]

#print axioms changeAP
#print axioms catAP
#print axioms addPad
#print axioms padCat
#print axioms loopSum
#print axioms loopAP
#print axioms loopBill
#print axioms bodyAP
#print axioms totalCat
end Ledger
end TripleSearch
