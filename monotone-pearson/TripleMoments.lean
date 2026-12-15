import TripleCubic
namespace TripleSearch

def lin (a b : Int) := 1000000*a + 236127*b
def state (a b : Bool) := lin (bit a) (bit b)

theorem factor (a b c d : Int) : dot rounded a b c d = lin a b * lin c d := by
  unfold lin dot rounded
  simp only [Int.add_mul,Int.mul_add,Int.mul_assoc,
    Int.mul_left_comm a (1000000:Int),Int.mul_left_comm a (236127:Int),
    Int.mul_left_comm b (1000000:Int),Int.mul_left_comm b (236127:Int)]
  omega

def top (a b c d : Bool) (l : Int) :=
  (state a b+state c d)*(l-1)-2*state b c

theorem momentBound (a b c d : Bool) (l : Int) (hl : 2≤l) :
    let s := state c d-state a b
    let t := top a b c d l
    6*(s*s)*(l*l-1)+18*(t*t) ≤ cap rounded a b c d*l*(l*l-1) := by
  let r := state a b+state c d
  let f := bit a+bit c
  let g := bit b+bit d
  have e : lin f g = r := by unfold r f g state lin; simp only [Int.mul_add]; omega
  have m : lin (f+2*bit b) (g+2*bit c) = r+2*state b c := by
    rw [←e]; unfold state lin; simp only [Int.mul_add,Int.mul_left_comm (1000000:Int) 2,
      Int.mul_left_comm (236127:Int) 2]; omega
  have n : lin (bit c-bit a) (bit d-bit b) = state c d-state a b := by
    unfold state lin; simp only [Int.mul_sub]; omega
  have p := costAt roundedOK a b c d l hl
  simp only [sqSum,factor] at p
  rw [e,m,n] at p
  have x : top a b c d l=r*l-(r+2*state b c) := by
    unfold top r; rw [Int.mul_sub,Int.mul_one]; omega
  have u (w : Int) :
      (r*l-w)*(r*l-w)=r*r*l*l-2*(r*w)*l+w*w := by
    simp only [Int.sub_mul,Int.mul_sub,Int.mul_assoc,Int.mul_left_comm l r,
      Int.mul_left_comm w r,Int.mul_comm l w]; omega
  simp only [x,u]; exact p

theorem coefficient (a b c d : Bool) :
    cap rounded a b c d=9333744000000+
      2777767920258*(bit (a != b)-bit (c != d)) := by rfl

#print axioms momentBound
#print axioms coefficient
end TripleSearch
