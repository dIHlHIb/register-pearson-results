import ConeChange
namespace TripleSearch.Frame
open BlockError Coherent CorrelationKernel
open Ledger MarginRaw PatternBound Trace
open Universal


def acceptable (p : Vec) : Bool := p.all (fun i => decide (0≤i))

def bisect : Nat → Vec → Bool
  | 0,p => acceptable p
  | n+1,p => acceptable p ||
    (bisect n (transform 2 1 0 1 p) && bisect n (transform 1 0 1 2 p))

theorem pass {p : Vec} (h : acceptable p=true) (x y : Int) (a : 0≤x) (b : 0≤y) :
    0≤form p x y := by
  unfold acceptable at h
  simp only [List.all_eq_true,decide_eq_true_eq] at h
  exact positiveList h _ _ a b

theorem undouble {p : Vec} {x y : Int} (h : 0≤form p (2*x) (2*y)) :
    0≤form p x y := by
  rw [doubleForm] at h
  have pos : 0<(2:Int)^(p.length-1) := Int.pow_pos (by decide)
  exact Int.le_of_mul_le_mul_left (by rwa [Int.mul_zero]) pos

theorem validTree {p : Vec} {n : Nat} (h : bisect n p=true) (x y : Int)
    (a : 0≤x) (b : 0≤y) : 0≤form p x y := by
  induction n generalizing p x y with
  | zero => exact pass h x y a b
  | succ n ih =>
    simp only [bisect,Bool.or_eq_true,Bool.and_eq_true] at h
    rcases h with q|⟨l,r⟩
    · exact pass q x y a b
    apply undouble
    by_cases u : y≤x
    · have w := ih l (x-y) (2*y) (by omega) (by omega)
      rwa [changeEq,show 2*(x-y)+1*(2*y)=2*x by omega,
        show 0*(x-y)+1*(2*y)=2*y by omega] at w
    have w := ih r (2*x) (y-x) (by omega) (by omega)
    rwa [changeEq,show 1*(2*x)+0*(y-x)=2*x by omega,
      show 1*(2*x)+2*(y-x)=2*y by omega] at w

def intervalCheck (p : Vec) := bisect 6 (transform 1 1 1 (-1) p)

/-- Certify nonnegativity at all rational points in [-1,1].
    The value is homogenized at the positive denominator. -/
theorem intervalSound {p : Vec} (h : intervalCheck p=true) (u v : Int)
    (a : -v≤u) (b : u≤v) : 0≤form p v u := by
  have t := validTree h (v+u) (v-u) (by omega) (by omega)
  rw [changeEq,show 1*(v+u)+1*(v-u)=2*v by omega,
    show 1*(v+u)+ -1*(v-u)=2*u by omega] at t
  exact undouble t

#print axioms validTree
#print axioms intervalSound
end TripleSearch.Frame
