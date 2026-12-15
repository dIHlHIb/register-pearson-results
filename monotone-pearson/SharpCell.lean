import SharpBound
namespace TripleSearch.Lag
open BlockError Coherent CorrelationKernel MarginRaw PatternBound Trace

open Ledger
def ramp (h : Nat) := ap (1-3*(h:Int)) 2
def wave (h : Nat) := loop (3*h) (ramp h)
def bits (h : Nat) : Seq := fun j => if j%(3*h)<h then 0 else 1

theorem bitsBinary (h : Nat) : binary (bits h) := by
  intro j;unfold bits;split <;> simp

theorem onCell (h i : Nat) (hp : 0<h) (hi : i≤h) (y : Seq) :
    product (bits h) y (3*h) i=total (2*h) (shift y (h-i)) := by
  unfold product
  rw [show 3*h=h-i+2*h+i by omega,splitSum,splitSum]
  have a : total (h-i) (fun j => y j*bits h (i+j))=0 := by
    apply zeros; intro j hj
    rw [bits,Nat.mod_eq_of_lt (show i+j<3*h by omega),if_pos (by omega),Int.mul_zero]
  have b : total i (fun j => y (h-i+2*h+j)*bits h (i+(h-i+2*h+j)))=0 := by
    apply zeros;intro j hj
    rw [bits,show i+(h-i+2*h+j)=j+3*h by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega),if_pos (by omega),Int.mul_zero]
  rw [a,b,Int.zero_add,Int.add_zero]
  apply congrSum;intro j hj
  rw [bits,Nat.mod_eq_of_lt (by omega),if_neg (by omega),Int.mul_one]
  rfl

theorem signal (h i : Nat) (hp : 0<h) (hi : i≤h) :
    product (bits h) (ramp h) (3*h) i=2*(h:Int)*(h-2*i) := by
  have e : shift (ramp h) (h-i)=ap (1-3*(h:Int)+(h-i:Nat)*2) 2 := by
    funext j; simp only [shift,ramp,ap,Int.natCast_add,Int.add_mul,Int.add_assoc]
  rw [onCell _ _ hp hi,e,Int.ofNat_sub hi]
  have g := progression (1-3*(h:Int)+((h-i:Nat):Int)*2) 2 (2*h)
  rw [Int.natCast_mul,Int.ofNat_sub hi] at g
  rw [show (((2:Nat):Int))=2 by rfl,
    show 2*(1-3*(h:Int)+((h:Int)-i)*2)+(2*h-1)*2=2*((h:Int)-2*i) by omega,
    Int.mul_left_comm _ 2] at g
  omega

theorem massCell (h : Nat) :
    total (3*h) (ramp h)=0 ∧ total (3*h) (sq (ramp h))=h*denom h := by
  have z := progression (1-3*(h:Int)) 2 (3*h)
  have u := squares (1-3*(h:Int)) 2 (3*h)
  have e : 2*(1-3*(h:Int))+(((3*h:Nat):Int)-1)*2=0 := by omega
  rw [e,Int.mul_zero] at z
  rw [e,Int.mul_zero,Int.mul_zero,Int.zero_add,Int.natCast_mul,show ((3:Nat):Int)=3 by rfl,
    show 3*(h:Int)*(3*h)=9*((h:Int)*h) by rw [show (9:Int)=3*3 by decide];ac_rfl] at u
  rw [show 3*(h:Int)*((9*(h*h)-1)*(2*2))=12*((h:Int)*denom h) by
    unfold denom;rw [show (12:Int)=3*2*2 by decide];ac_rfl] at u
  unfold ramp;omega

#print axioms bitsBinary
#print axioms onCell
#print axioms signal
#print axioms massCell
end TripleSearch.Lag
