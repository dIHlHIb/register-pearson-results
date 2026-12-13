import Std

/-! Ten prefix convolutions of four bucket moments recover the
    signed cubic sum of all pairs with a strictly earlier bucket sum.
    Positions are natural numbers. Offsets and weights use integer
    arithmetic so crossing the evaluation point causes no truncation. -/
namespace BucketMoment

abbrev Event := Nat × Int
abbrev Stream := Nat → Int

def moment (h p : Nat) (xs : List Event) (u : Nat) : Int :=
  (xs.map (fun x => if x.1/h=u then x.2*(x.1:Int)^p else 0)).sum

def conv (f g : Stream) : Nat → Int
  | 0 => f 0*g 0
  | d+1 => f (d+1)*g 0 + conv f (fun j => g (j+1)) d

def pref (f : Stream) : Nat → Int
  | 0 => 0
  | n+1 => pref f n + f n

def terms (h L : Nat) (xs ys : List Event) (F : Int → Int → Int) : Int :=
  (xs.map (fun x => (ys.map (fun y =>
    if x.1/h+y.1/h<L then x.2*y.2*F x.1 y.1 else 0)).sum)).sum

def channel (h L : Nat) (xs ys : List Event) (p q : Nat) :=
  pref (conv (moment h p xs) (moment h q ys)) L

private def impulse (i : Nat) (a : Int) : Stream := fun d => if i=d then a else 0

private theorem momentCons (h p : Nat) (x : Event) (xs : List Event) :
    moment h p (x::xs)=
      fun i => impulse (x.1/h) (x.2*(x.1:Int)^p) i + moment h p xs i := rfl

private theorem convLeft (f g z : Stream) (d : Nat) :
    conv (fun i => f i+g i) z d=conv f z d+conv g z d := by
  induction d generalizing z with
  | zero => simp [conv,Int.add_mul]
  | succ d ih => rw [conv,conv,conv,ih,Int.add_mul]; omega

private theorem convRight (z f g : Stream) (d : Nat) :
    conv z (fun i => f i+g i) d=conv z f d+conv z g d := by
  induction d generalizing f g with
  | zero => simp [conv,Int.mul_add]
  | succ d ih =>
    rw [conv,conv,conv,ih (fun i => f (i+1)) (fun i => g (i+1)),Int.mul_add]
    omega

private theorem convZero (f : Stream) (d : Nat) :
    conv (fun _ => 0) f d=0 ∧ conv f (fun _ => 0) d=0 := by
  induction d generalizing f with
  | zero => simp [conv]
  | succ d ih =>
    constructor
    · simp only [conv,Int.zero_mul,Int.zero_add]
      exact (ih _).1
    · simp only [conv,Int.mul_zero,Int.zero_add]
      exact (ih _).2

private theorem delta (i j : Nat) (a b : Int) (d : Nat) :
    conv (impulse i a) (impulse j b) d = if i+j=d then a*b else 0 := by
  induction d generalizing j with
  | zero =>
    by_cases hi : i=0 <;> by_cases hj : j=0 <;>
      simp [impulse,conv,hi,hj,show i+j=0 ↔ i=0 ∧ j=0 by omega]
  | succ d ih =>
    rw [conv]
    cases j with
    | zero =>
      rw [show (fun j => impulse 0 b (j+1))=(fun _ => 0) by funext j; simp [impulse],
        (convZero _ _).2]
      by_cases hi : i=d+1 <;> simp [impulse,hi]
    | succ j =>
      rw [show (fun r => impulse (j+1) b (r+1))=impulse j b by funext r; simp [impulse],
        ih]
      simp [impulse,show i+(j+1)=d+1 ↔ i+j=d by omega]

private theorem prefAdd (f g : Stream) (L : Nat) :
    pref (fun i => f i+g i) L=pref f L+pref g L := by
  induction L with
  | zero => rfl
  | succ L ih => simp only [pref,ih]; omega

private theorem atom (i j : Nat) (a b : Int) (L : Nat) :
    pref (conv (impulse i a) (impulse j b)) L = if i+j<L then a*b else 0 := by
  induction L with
  | zero => simp [pref]
  | succ L ih =>
    rw [pref,ih,delta]
    split <;> split <;> split <;> omega

private theorem prefZero (f : Stream) (L : Nat) (off : ∀ i, f i=0) :
    pref f L=0 := by
  induction L with
  | zero => rfl
  | succ L ih => rw [pref,ih,off,Int.add_zero]

private theorem oneRow (h L p q : Nat) (x : Event) (ys : List Event) :
    pref (conv (impulse (x.1/h) (x.2*(x.1:Int)^p)) (moment h q ys)) L =
    (ys.map (fun y => if x.1/h+y.1/h<L then x.2*y.2*((x.1:Int)^p*(y.1:Int)^q)
      else 0)).sum := by
  induction ys with
  | nil =>
    change pref (conv _ (fun _ => 0)) L=0
    exact prefZero _ _ (fun i => (convZero _ i).2)
  | cons y ys ih =>
    let z := impulse (x.1/h) (x.2*(x.1:Int)^p)
    rw [momentCons,show ∀ f g, conv z (fun i => f i+g i)=
      (fun i => conv z f i+conv z g i) from fun f g => funext (convRight z f g)]
    unfold z
    rw [prefAdd,atom,ih,List.map_cons,List.sum_cons]
    split
    · congr 1; ac_rfl
    · rfl

theorem monomial (h L : Nat) (xs ys : List Event) (p q : Nat) :
    terms h L xs ys (fun i j => i^p*j^q)=channel h L xs ys p q := by
  induction xs with
  | nil =>
    change 0=pref (conv (fun _ => 0) _) L
    exact (prefZero _ _ (fun i => (convZero _ i).1)).symm
  | cons x xs ih =>
    unfold channel at *
    rw [momentCons,show ∀ f g z, conv (fun i => f i+g i) z=
      (fun i => conv f z i+conv g z i) from fun f g z => funext (convLeft f g z),
      prefAdd,oneRow,←ih]
    rfl

private theorem mapAdd (l : List Event) (f g : Event → Int) :
    (l.map (fun e => f e+g e)).sum=(l.map f).sum+(l.map g).sum := by
  induction l with
  | nil => rfl
  | cons e l ih => simp only [List.map_cons,List.sum_cons,ih]; omega

private theorem mapMul (l : List Event) (a : Int) (f : Event → Int) :
    (l.map (fun e => a*f e)).sum=a*(l.map f).sum := by
  induction l with
  | nil => simp
  | cons e l ih => simp only [List.map_cons,List.sum_cons,ih,Int.mul_add]

private theorem termsAdd (h L : Nat) (xs ys : List Event) (f g : Int → Int → Int) :
    terms h L xs ys (fun i j => f i j+g i j)=terms h L xs ys f+terms h L xs ys g := by
  unfold terms
  rw [←mapAdd]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  rw [←mapAdd]
  apply congrArg List.sum
  apply List.map_congr_left
  intro y _
  split <;> simp [Int.mul_add]

private theorem termsSub (h L : Nat) (xs ys : List Event) (f g : Int → Int → Int) :
    terms h L xs ys (fun i j => f i j-g i j)=terms h L xs ys f-terms h L xs ys g := by
  have a := termsAdd h L xs ys (fun i j => f i j-g i j) g
  rw [show (fun i j => f i j-g i j+g i j)=f by funext i j; omega] at a
  omega

private theorem termsMul (h L : Nat) (xs ys : List Event) (a : Int) (f : Int → Int → Int) :
    terms h L xs ys (fun i j => a*f i j)=a*terms h L xs ys f := by
  unfold terms
  rw [←mapMul]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  rw [←mapMul]
  apply congrArg List.sum
  apply List.map_congr_left
  intro y _
  split
  · dsimp only; ac_rfl
  · rw [Int.mul_zero]

def cubic (t : Int) := t^3-t

def evaluate (k s0 s1 s2 s3 : Int) :=
  (k^3-k)*s0-(3*k^2-1)*s1+3*k*s2-s3

theorem expand (k i j : Int) :
    cubic (k-i-j)=evaluate k
      (i^0*j^0)
      (i^1*j^0+i^0*j^1)
      (i^2*j^0+2*(i^1*j^1)+i^0*j^2)
      (i^3*j^0+3*(i^2*j^1)+3*(i^1*j^2)+i^0*j^3) := by
  simp only [evaluate,cubic,Int.pow_succ,Int.pow_zero,Int.mul_one,Int.one_mul,
    Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul]
  simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  simp only [←Int.mul_assoc]
  omega

def readout (h L : Nat) (xs ys : List Event) (k : Int) :=
  let c := channel h L xs ys
  evaluate k (c 0 0) (c 1 0+c 0 1) (c 2 0+2*c 1 1+c 0 2)
    (c 3 0+3*c 2 1+3*c 1 2+c 0 3)

theorem bucketSum (h L : Nat) (xs ys : List Event) (k : Int) :
    terms h L xs ys (fun i j => cubic (k-i-j))=readout h L xs ys k := by
  rw [show (fun i j => cubic (k-i-j))=(fun i j => evaluate k
      (i^0*j^0) (i^1*j^0+i^0*j^1)
      (i^2*j^0+2*(i^1*j^1)+i^0*j^2)
      (i^3*j^0+3*(i^2*j^1)+3*(i^1*j^2)+i^0*j^3))
      from funext fun i => funext (expand k i)]
  unfold readout
  simp only [evaluate,termsAdd,termsSub,termsMul,monomial]

/-- Strictly earlier bucket sums, with the cutoff and cubic center
    determined by the same natural sample index. -/
theorem earlier (h k : Nat) (xs ys : List Event) :
    (xs.map (fun x => (ys.map (fun y =>
      if x.1/h+y.1/h<k/h then x.2*y.2*cubic ((k:Int)-x.1-y.1)
      else 0)).sum)).sum=readout h (k/h) xs ys k :=
  bucketSum h (k/h) xs ys k

/-- The eleventh product convolves unsigned masses. -/
def massRow (h : Nat) (xs : List Event) (d : Nat) : Int :=
  (xs.map (fun x => if x.1/h=d then (x.2.natAbs:Int) else 0)).sum

def diag (h d : Nat) (xs ys : List Event) : Nat :=
  (xs.map (fun x => (ys.map (fun y =>
    if x.1/h+y.1/h=d then x.2.natAbs*y.2.natAbs else 0)).sum)).sum

private theorem massCons (h : Nat) (x : Event) (xs : List Event) :
    massRow h (x::xs)=fun i => impulse (x.1/h) x.2.natAbs i + massRow h xs i := rfl

private theorem diagRow (h d : Nat) (x : Event) (ys : List Event) :
    conv (impulse (x.1/h) x.2.natAbs) (massRow h ys) d =
      (((ys.map (fun y => if x.1/h+y.1/h=d then x.2.natAbs*y.2.natAbs else 0)).sum:Nat):Int) := by
  induction ys with
  | nil => exact (convZero _ d).2
  | cons y ys ih =>
    rw [massCons,convRight,delta,ih,List.map_cons,List.sum_cons,Int.natCast_add]
    split
    · rw [Int.natCast_mul]
    · rfl

theorem eleventh (h d : Nat) (xs ys : List Event) :
    conv (massRow h xs) (massRow h ys) d=(diag h d xs ys:Int) := by
  induction xs with
  | nil => exact (convZero _ d).1
  | cons x xs ih =>
    rw [massCons,convLeft,diagRow,ih]
    simp only [diag,List.map_cons,List.sum_cons,Int.natCast_add]

#print axioms eleventh
#print axioms monomial
#print axioms expand
#print axioms bucketSum
#print axioms earlier
end BucketMoment
