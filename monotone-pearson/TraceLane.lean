import TraceDigits
namespace TripleSearch.Trace
open BlockError Coherent CorrelationKernel

open Ledger MarginRaw

structure Lane where
  h : Nat
  a : Int
  b : Seq

def pulse (h : Nat) (a : Int) := cat h (fun _ => a) zero
def flip (b : Seq) : Seq := fun i => 1-b i
def Lane.len (c : Lane) (n : Nat) := c.h+n+(c.h+n)
def Lane.text (c : Lane) (n : Nat) := cat (c.h+n) c.b (flip c.b)
def Lane.wave (c : Lane) (n : Nat) :=
  cat (c.h+n) (pulse c.h c.a) (pulse c.h (-c.a))
def Lane.value (c : Lane) (i : Nat) :=
  c.a*total c.h (fun j => 2*c.b (i+j)-1)
def Lane.power (c : Lane) := 2*((c.h:Int)*(c.a*c.a))

theorem pulseAP (h n : Nat) (a : Int) : AP (pulse h a) (h+n) 2 :=
  catAP (.atom a 0 (by intros;simp)) (zeroAP n)

theorem pulseLaws (h n : Nat) (a : Int) :
    total (h+n) (pulse h a)=(h:Int)*a ∧
    total (h+n) (sq (pulse h a))=(h:Int)*(a*a) := by
  have e : sq (pulse h a)=pulse h (a*a) := by
    funext i; simp only [sq,pulse,cat,zero];split <;> simp
  rw [e,pulse,pulse,totalCat,totalCat]
  rw [show total n zero=0 from zeros _ _ (by intros; rfl)]
  simp only [zero,Carrier.flat,Int.mul_zero,Int.add_zero,and_self]

theorem sqCat (h : Nat) (x y : Seq) : sq (cat h x y)=cat h (sq x) (sq y) := by
  funext i; simp only [sq,cat];split <;> rfl

theorem laneLaws (c : Lane) (n : Nat) :
    AP (c.wave n) (c.len n) 4 ∧ total (c.len n) (c.wave n)=0 ∧
    total (c.len n) (sq (c.wave n))=c.power ∧
    2*total (c.len n) (c.text n)=(c.len n:Int) := by
  refine ⟨catAP (pulseAP _ _ _) (pulseAP _ _ _),?_⟩
  unfold Lane.len Lane.wave Lane.text Lane.power
  rw [sqCat,totalCat,totalCat,totalCat,(pulseLaws _ _ _).1,(pulseLaws _ _ _).1,
      (pulseLaws _ _ _).2,(pulseLaws _ _ _).2,Int.mul_neg,Int.neg_mul_neg]
  unfold flip
  rw [Carrier.sub,Carrier.flat,Int.mul_one]; omega

theorem pulseValue (x b : Seq) (h n i : Nat) (a : Int) (hi : i≤n)
    (fits : ∀ j, j<h+n → x j=b j) :
    product x (pulse h a) (h+n) i=a*total h (fun j => b (i+j)) := by
  rw [product,truncate h (h+n) _ (by omega),←PatternBound.left]
  · apply congrSum
    intro j hj
    rw [fits _ (by omega)]
    simp [pulse,cat,hj]
  · intro j hj _
    simp [pulse,cat,show ¬j<h by omega,zero]

theorem laneValue (c : Lane) (x : Seq) (n i : Nat) (hi : i≤n)
    (fits : ∀ j, j<c.len n → x j=c.text n j) :
    product x (c.wave n) (c.len n) i=c.value i := by
  have first : product x (c.wave n) (c.h+n) i=product x (pulse c.h c.a) (c.h+n) i := by
    apply congrSum; intro j hj; simp [Lane.wave,cat,hj]
  have left (j : Nat) (hj : j<c.h+n) : x j=c.b j := by
    rw [fits j (by unfold Lane.len; omega)]; simp [Lane.text,cat,hj]
  have right (j : Nat) (hj : j<c.h+n) : shift x (c.h+n) j=flip c.b j := by
    rw [shift,fits _ (by unfold Lane.len;omega)]
    exact congrFun (shiftCat (c.h+n) c.b (flip c.b)) j
  rw [Lane.len,splitProduct,first,Lane.wave,shiftCat,
      pulseValue _ _ _ _ _ _ hi left,pulseValue _ _ _ _ _ _ hi right,Lane.value]
  simp only [flip,Carrier.sub,PatternBound.left,Int.neg_mul,Int.mul_sub,
    Int.mul_left_comm c.a 2]
  omega

#print axioms pulseAP
#print axioms pulseLaws
#print axioms laneLaws
#print axioms pulseValue
#print axioms laneValue
end TripleSearch.Trace
