import SlopeSpan
import SlopeLocal
namespace RegisterLimit
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero cancel)
open Slope (mul mul_add cancelR delta delta_spec delta_eq)
variable {G : Type} [Group G] {S : G → Prop} {u j k : Nat} {g x y : G}

theorem opposite (x : G) : x + -x = 0 := by rw [add_comm,neg_add]
theorem oppEq {a b : G} (e : a+b=0) : b= -a :=
  cancel _ _ _ (e.trans (opposite _).symm)
theorem oppSum (x y : G) : -(x+y) = -x + -y := by
  symm; apply oppEq
  rw [add_assoc,←add_assoc y,add_comm y,add_assoc (-x),opposite,rightZero,opposite]
theorem oppOpp (x : G) : - -x=x := (oppEq (neg_add x)).symm
theorem oppZero : -(0:G) = 0 := (oppEq (zero_add _)).symm
theorem shuffle (a b c d : G) : a+b+(c+d)=a+c+(b+d) := by
  rw [add_assoc, ←add_assoc b,add_comm b,add_assoc c,← add_assoc]

def shift (g : G) (z : Int) := mul g z.toNat + -mul g (-z).toNat
theorem shift_spec (g : G) {a b : Nat} {z : Int} (e : z=(a:Int)-b) :
    shift g z + mul g b = mul g a := by
  have t : a + (-z).toNat = z.toNat + b := by omega
  apply cancelR _ _ (mul g (-z).toNat)
  rw [shift,add_assoc,←mul_add,←mul_add, t, mul_add, mul_add, add_comm (mul g b),
    ←add_assoc,add_assoc (mul g _),neg_add,rightZero]
theorem shiftN (g : G) (n : Nat) : shift g n=mul g n := by
  have t := shift_spec g (a:=n) (b:=0) (z:=(n:Int)) (by omega)
  rwa [show mul g 0=0 from rfl,rightZero] at t
theorem shift0 (g : G) : shift g 0=0 := shiftN g 0
theorem shift1 (g : G) : shift g 1=g := by
  change shift g (1:Nat)=g
  rw [shiftN,mul,mul,rightZero]
theorem shiftAdd (g : G) (a b : Int) : shift g (a+b) = shift g a + shift g b := by
  apply cancelR _ _ (mul g ((-a).toNat+(-b).toNat))
  rw [shift_spec g (a:=a.toNat+b.toNat) (by omega),mul_add,mul_add,shuffle,
    shift_spec g (a:=a.toNat) (by omega),shift_spec g (a:=b.toNat) (by omega)]
theorem shiftNeg (g : G) (z : Int) : shift g (-z) = -shift g z := by
  apply oppEq
  rw [← shiftAdd,Int.add_right_neg,shift0]

def Centered (S : G → Prop) := S 0 ∧ ∀ x, S x → S (-x)

inductive Ball (S : G → Prop) : Nat → G → Prop
  | zero : Ball S 0 0
  | cons {n : Nat} {x y : G} : S x → Ball S n y → Ball S (n+1) (x+y)

theorem Ball.single (hx : S x) : Ball S 1 x := by
  simpa only [rightZero] using Ball.cons hx Ball.zero
theorem Ball.mono (a : Centered S) (e : j≤k) (p : Ball S j x) : Ball S k x := by
  induction e with
  | refl => exact p
  | step _ ih => simpa only [zero_add] using cons a.1 ih
theorem Ball.add (p : Ball S j x) (r : Ball S k y) : Ball S (j+k) (x+y) := by
  induction p with
  | zero => simpa only [zero_add,Nat.zero_add]
  | cons h _ ih => rw [Nat.succ_add,add_assoc]; exact .cons h ih
theorem Ball.neg (a : Centered S) (p : Ball S j x) : Ball S j (-x) := by
  induction p with
  | zero => rw [oppZero]; exact .zero
  | cons h _ ih => rw [oppSum]; exact .cons (a.2 _ h) ih
theorem Ball.shiftMem (a : Centered S) (hg : S g) (z : Int) :
    Ball S z.natAbs (shift g z) := by
  have t (n : Nat) : Ball S n (mul g n) := by
    induction n with
    | zero => exact .zero
    | succ i ih => exact .cons hg ih
  cases z with
  | ofNat n => change Ball S n (shift g n); rw [shiftN]; exact t _
  | negSucc n => rw [Int.negSucc_eq,shiftNeg,←Int.natCast_succ,shiftN]
                 exact (t _).neg a

def Axis (S : G → Prop) (g : G) (u : Nat) :=
  S g ∧ ∀ (z : Int), z.natAbs ≤ 12*u → ∀ n, Ball S n (shift g z) → z.natAbs ≤ n

theorem Axis.inject (a : Axis S g u) {z : Int} (le : z.natAbs ≤ 12*u)
    (e : shift g z = 0) : z = 0 := by
  have := a.2 z le 0 (by rw [e]; exact .zero)
  omega
#print axioms Axis.inject
end RegisterLimit
