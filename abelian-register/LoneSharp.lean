import FreeSharp
namespace WordSum
open UniqueSum UniqueSum.Group
open Slope (mul mul_add delta delta_eq delta_spec cancelR imageLower imageExhaust shortCover)
open RegisterLower (rightZero cancel)
variable {G : Type} [Group G]
variable {A B C : G → Prop} {a b : Row G} {l r t : List (Row G)}
  {d e : G} {i j n m k L J : Nat}
namespace Mixed
variable {X Y D U : G → Prop} {x y z : G} {p q w : List G} {u v b c : Nat}

namespace Lone
def swap (i : Nat) := if i=1 then 2 else if i=2 then 1 else i

theorem revertIndex (i : Nat) : swap (swap i)=i := by
  unfold swap; (repeat' split) <;> omega

variable {N : Nat} [NeZero N]
local instance circle (M : Nat) [NeZero M] : Group (Fin M) := RegisterBridge.cyclicGroup M
open Circle

theorem sharp (size : m+1=N) (long : 3≤m) :
    ∃ a : Row (Fin N), a.n=m ∧ safe [a] ∧ card a.set=N ∧ ∀ d w, Coords a d w → ¬Free d w := by
  let e := step N
  have f : Free e m := by
    rw [show m=N-1 by omega]
    exact circleFree (by omega)
  let a : Row (Fin N) := ⟨m,long,fun i => mul e (swap i),rfl,by
    intro i j ij hj b
    have s (u) (h : u≤m) : swap u≤m := by unfold swap; (repeat' split) <;> omega
    have t := congrArg swap (f.inj (s i (by omega)) (s j hj) b)
    rw [revertIndex,revertIndex] at t; omega⟩
  have n : a.n=m := rfl
  have sz := rowSize a
  have ub := bound a.set
  have cnt : (elems (G:=Fin N)).length=N := RegisterBridge.order _
  refine ⟨a,n,⟨trivial,(nilApart _).symm⟩,by omega,?_⟩
  rintro d w ⟨c,b,t,g,h⟩ ok
  have boundW := bound (ray d w)
  rw [raySize ok] at boundW
  rw [n] at t g h
  have v (i) (lo : 2≤i) (hi : i≤m) : c 2+i≤c i+2 := by
    induction i with
    | zero => omega
    | succ i ih =>
      by_cases a : i=1
      · rw [a]; exact Nat.le_refl _
      have := ih (by omega) (by omega)
      have := g i _ (show i<i+1 by omega) hi
      omega
  have := v m (by omega) (by omega)
  have := g 0 1 (by omega) (by omega)
  have := g 1 2 (by omega) (by omega)
  have u := h 1 (by omega)
  have z := h 2 (by omega)
  rw [show c 1=1 by omega,show mul d 1=d from rightZero _] at u
  rw [show c 2=2 by omega,←u] at z
  change mul e 1=mul (mul e 2) 2 at z
  rw [mulTimes] at z
  apply f 3 (by omega) long
  exact cancelR _ _ (mul e 1) (by rw [←mul_add,zero_add]; exact z.symm)

#print axioms sharp
end Lone

end Mixed
end WordSum
