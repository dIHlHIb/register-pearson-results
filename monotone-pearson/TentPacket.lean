import TentLoss

/-! Four consecutive signed tents, with the same half-open segment
convention as monotone_sum.py. All polynomial identities concern the
actual integer sample sums. -/
namespace TentPacket
open TentLoss

def join (n : Nat) (f g : Nat → Int) (i : Nat) : Int :=
  if i<n then f i else g (i-n)

def tent (h : Nat) : Nat → Int :=
  join h (fun i => (i:Int)) (fun i => if i<h then (h:Int)-(i:Int) else 0)

def packet (h : Nat) : Nat → Int :=
  let w := 2*h
  let f := tent h
  let g := fun i => -f i
  join w f (join w g (join w g f))

def moment (n : Nat) (f : Nat → Int) : Int := total n (fun i => (i:Int)*f i)

private theorem extSum (n : Nat) (f g : Nat → Int) (eq : ∀ i, i<n → f i=g i) :
    total n f = total n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total,total,ih (fun i hi => eq i (by omega)),eq n (by omega)]

private theorem addSum (n : Nat) (f g : Nat → Int) :
    total n (fun i => f i+g i) = total n f + total n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total,ih]; omega

private theorem scaleSum (n : Nat) (a : Int) (f : Nat → Int) :
    total n (fun i => a*f i) = a*total n f := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,total,ih,Int.mul_add]

private theorem negSum (n : Nat) (f : Nat → Int) :
    total n (fun i => -f i) = -(total n f) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total,ih]; omega

private theorem splitSum (n m : Nat) (f : Nat → Int) :
    total (n+m) f = total n f + total m (fun i => f (n+i)) := by
  induction m with
  | zero => simp [total]
  | succ m ih =>
    change total (n+m) f + f (n+m) = total n f + (total m _ + f (n+m))
    rw [ih]; omega

private theorem leftSum (n : Nat) (f g : Nat → Int) :
    total n (join n f g) = total n f :=
  extSum _ _ _ (fun i hi => by simp [join,hi])

private theorem rightJoin (n i : Nat) (f g : Nat → Int) :
    join n f g (n+i)=g i := by
  simp [join,show ¬ n+i<n by omega,show n+i-n=i by omega]

private theorem sumJoin (n m : Nat) (f g : Nat → Int) :
    total (n+m) (join n f g) = total n f + total m g := by
  rw [splitSum,leftSum]
  simp only [rightJoin]

private theorem momentJoin (n m : Nat) (f g : Nat → Int) :
    moment (n+m) (join n f g) = moment n f + (n:Int)*total m g + moment m g := by
  unfold moment
  rw [splitSum]
  have left := extSum n (fun i => (i:Int)*join n f g i) (fun i => (i:Int)*f i)
    (fun i hi => by simp [join,hi])
  rw [left]
  simp only [rightJoin,Int.natCast_add,Int.add_mul]
  rw [addSum,scaleSum]
  omega

private theorem energyJoin (n m : Nat) (f g : Nat → Int) :
    energy (join n f g) (n+m) = energy f n + energy g m := by
  unfold energy
  rw [splitSum]
  have left := extSum n (fun i => join n f g i * join n f g i) (fun i => f i*f i)
    (fun i hi => by simp [join,hi])
  rw [left]; simp only [rightJoin]

private theorem momentNeg (n : Nat) (f : Nat → Int) :
    moment n (fun i => -f i) = -moment n f := by
  simp only [moment,Int.mul_neg,negSum]

private theorem energyNeg (n : Nat) (f : Nat → Int) :
    energy (fun i => -f i) n = energy f n := by
  simp only [energy,Int.neg_mul,Int.mul_neg,Int.neg_neg]

theorem tent_up (h i : Nat) (hi : i<h) : tent h i=(i:Int) := by simp [tent,join,hi]

theorem tent_down (h i : Nat) (hi : i<h) : tent h (h+i)=(h:Int)-(i:Int) := by
  simp [tent,rightJoin,hi]

private theorem four (h : Nat) : 8*h = 2*h+(2*h+(2*h+2*h)) := by omega

theorem packet_zero_sum (h : Nat) : total (8*h) (packet h)=0 := by
  rw [four]
  simp only [packet,sumJoin,negSum]
  omega

theorem packet_zero_moment (h : Nat) : moment (8*h) (packet h)=0 := by
  rw [four]
  simp only [packet,momentJoin,sumJoin,negSum,momentNeg,Int.mul_add,Int.mul_neg]
  omega

private def ascending (h : Nat) := total h (fun i => (i:Int)*(i:Int))
private def descending (h : Nat) :=
  total h (fun i => ((h:Int)-(i:Int))*((h:Int)-(i:Int)))

private theorem tent_halves (h : Nat) : energy (tent h) (2*h)=ascending h+descending h := by
  unfold tent
  rw [show 2*h=h+h by omega,energyJoin]
  apply congrArg (fun k => ascending h+k)
  apply extSum
  intro i hi
  simp [hi]

private theorem descending_next (h : Nat) :
    descending (h+1)=((h:Int)+1)*((h:Int)+1)+descending h := by
  unfold descending
  rw [show h+1=1+h by omega,splitSum]
  simp only [total,Int.natCast_add,Int.natCast_one,Int.natCast_zero,Int.sub_zero,Int.zero_add]
  rw [Int.add_comm 1 (h:Int)]
  apply congrArg (fun k => ((h:Int)+1)*((h:Int)+1)+k)
  apply extSum
  intro i _
  rw [show (h:Int)+1-(1+(i:Int))=(h:Int)-i by omega]

private theorem tent_energy (h : Nat) :
    3*energy (tent h) (2*h) = 2*((h:Int)*(h:Int)*(h:Int))+(h:Int) := by
  rw [tent_halves]
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [descending_next]
    change 3*((ascending h+(h:Int)*(h:Int)) + (((h:Int)+1)*((h:Int)+1)+descending h)) = _
    simp only [Int.natCast_succ,Int.mul_add,Int.add_mul,Int.mul_one,Int.one_mul,Int.mul_assoc] at ih ⊢
    omega

theorem packet_energy (h : Nat) :
    3*energy (packet h) (8*h)=4*(2*((h:Int)^3)+(h:Int)) := by
  rw [four]
  simp only [packet,energyJoin,energyNeg]
  have e := tent_energy h
  simp only [Int.pow_succ,Int.pow_zero,Int.one_mul]
  omega

#print axioms packet_zero_sum
#print axioms packet_zero_moment
#print axioms packet_energy
end TentPacket
