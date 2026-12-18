import GameSeparation
namespace TripleSearch.Frame
open BlockError Coherent CorrelationKernel
open Ledger MarginRaw PatternBound Trace
open Universal


abbrev Table := List Bool → Int

/-- Unnormalized product binary symmetric channel on a block of
    arbitrary length. Negative off-diagonal entries give an inverse. -/
def blur (a b : Int) (f : Table) : Table
  | [] => f []
  | x::w =>
    a*blur a b (fun l => f (x::l)) w + b*blur a b (fun l => f ((!x)::l)) w

theorem linearBlur (a b s t : Int) (f g : Table) (w : List Bool) :
    blur a b (fun l => s*f l+t*g l) w=s*blur a b f w+t*blur a b g w := by
  induction w generalizing f g with
  | nil => rfl
  | cons x w ih =>
    rw [blur,ih,ih,blur,blur]
    simp only [Int.mul_add,Int.mul_left_comm a s,Int.mul_left_comm a t,
      Int.mul_left_comm b s,Int.mul_left_comm b t];omega

theorem invertNoise (a b : Int) (f : Table) (w : List Bool) :
    blur a (-b) (blur a b f) w=(a*a-b*b)^w.length*f w := by
  induction w generalizing f with
  | nil => simp [blur]
  | cons x w ih =>
    rw [blur]
    simp only [blur,Bool.not_not,linearBlur,ih,List.length_cons,Int.pow_succ]
    simp only [Int.mul_add,Int.sub_mul,Int.mul_sub,Int.neg_mul,Int.mul_neg]
    simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    omega

theorem distinguish (a b : Int) (f g : Table) (n : Nat)
    (s : 0<a*a-b*b)
    (h : ∀ w : List Bool, w.length=n → blur a b f w=blur a b g w)
    (w : List Bool) (p : w.length=n) : f w=g w := by
  have aux (q r : Table) (i : List Bool)
      (e : ∀ u : List Bool, u.length=i.length → q u=r u) :
      blur a (-b) q i=blur a (-b) r i := by
    induction i generalizing q r with
    | nil => exact e [] rfl
    | cons x i ih =>
      rw [blur,blur]
      congr 1 <;> congr 1 <;> apply ih <;> intro v l <;> apply e <;> simp [l]
  have k := aux (blur a b f) (blur a b g) w (fun u t => h u (t.trans p))
  rw [invertNoise,invertNoise] at k
  exact Int.eq_of_mul_eq_mul_left (Int.ne_of_gt (Int.pow_pos s)) k

#print axioms invertNoise
#print axioms distinguish
end TripleSearch.Frame
