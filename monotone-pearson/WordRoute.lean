import WordReplace
namespace TripleSearch

namespace Replace
open Mode
variable {q : Nat → Mode} {x : Nat → Bool} {n j : Nat}

def marker (p : Mode) (a b : Bool) := if need p a b then ready else same
def tip (p : Mode) (a b : Bool) := if p=same then a else b

def route (q : Nat → Mode) (x : Nat → Bool) (n : Nat) (v : Bool) (i : Nat) :=
  if i=0 then q 0 else if i=n then q n else
  if i=1 then marker (q 0) (x 0) v else
  if i+1=n then marker (q n) (x n) v else same

def train (q : Nat → Mode) (x : Nat → Bool) (n : Nat) (v : Bool) (i : Nat) :=
  if i=0 then tip (q 0) (x 0) v else if i=n then x n else
  if i+1=n then tip (q n) (x n) v else v

theorem routeLegal (q : Nat → Mode) (x : Nat → Bool) (h : 3≤n) (v : Bool) :
    legal (route q x n v) (train q x n v) n := by
  intro i hi
  by_cases a : i=0
  · subst i
    simp only [route,train,if_pos,if_neg (show 1≠n by omega),
      if_neg (show 1+1≠n by omega),show 0+1=1 by rfl]
    have first (s : Mode) (a : Bool) :
        Transition s (marker s a v) (tip s a v) v := by
      cases s <;> cases a <;> cases v <;> unfold Transition <;> decide
    simpa using first (q 0) (x 0)
  by_cases z : i+1=n
  · subst n
    have final (s : Mode) (a : Bool) :
        Transition (marker s a v) s (tip s a v) a := by
      cases s <;> cases a <;> cases v <;> unfold Transition <;> decide
    simpa [route,train,a,show i≠1 by omega] using final (q (i+1)) (x (i+1))
  have one : i+1≠1 := by omega
  have lt : i≠n := by omega
  have notLast (p : Mode) (b : Bool) : marker p b v ≠ last := by
    unfold marker; split <;> decide
  have eqTip (p : Mode) (b : Bool) : marker p b v = same → v=tip p b v := by
    cases p <;> cases b <;> cases v <;> decide
  simp only [route,train,if_neg a,if_neg z,if_neg one,if_neg lt,
    if_neg (Nat.succ_ne_zero i)]
  by_cases d : i+1+1=n
  · rw [if_pos d,if_pos d]
    split <;> simp [Transition,notLast] <;> apply eqTip
  rw [if_neg d,if_neg d]
  split <;> simp [Transition,notLast]

theorem priceRoute (q : Nat → Mode) (x : Nat → Bool) (h : 3≤n) (v : Bool) :
    cost (route q x n v) n = tick (q 0) + tick (marker (q 0) (x 0) v) +
      tick (marker (q n) (x n) v) := by
  let f := route q x n v
  have m (k : Nat) (p : 2≤k) (r : k<n) :
      cost f k = tick (q 0)+tick (marker (q 0) (x 0) v) := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases z : k=1
      · subst k; simp [cost,f,route,show 1≠n by omega]
      rw [cost,ih (by omega) (by omega)]
      have t : f k=same := by
        simp [f,route,z,show k≠0 by omega,show k≠n by omega,show k+1≠n by omega]
      rw [t]; rfl
  have z := m (n-1) (by omega) (by omega)
  have b : f (n-1)=marker (q n) (x n) v := by
    simp [f,route,show n-1≠0 by omega,show n-1≠n by omega,show n-1≠1 by omega,
      Nat.sub_add_cancel (show 1≤n by omega)]
  have t := congrArg (fun i => cost f i) (show n=n-1+1 by omega)
  dsimp only at t
  rw [cost,z,b] at t; exact t

#print axioms routeLegal
#print axioms priceRoute
end Replace
end TripleSearch
