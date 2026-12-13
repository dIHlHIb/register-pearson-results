import ChipFrontier

/-! Allocate a finite code budget. Adjacent caps attain the minimum. -/
namespace Balanced
open Counting DetUpper

def fee (n g j : Nat) := max (g-1) (n-g*j)
def price (n g k : Nat) := fee n g k - fee n g (k+1)

theorem support (n g k j : Nat) :
    fee n g k + price n g k*k ≤ fee n g j + price n g k*j := by
  unfold price fee
  rw [Nat.mul_succ g k]
  let p := max (g-1) (n-g*k)-max (g-1) (n-(g*k+g))
  change max (g-1) (n-g*k)+p*k ≤ max (g-1) (n-g*j)+p*j
  have le : p≤g := by unfold p; omega
  by_cases flat : n≤g*k+(g-1)
  · have hp : p=0 := by unfold p; omega
    rw [hp]; omega
  by_cases low : j≤k
  · have diff := Nat.mul_le_mul_right (k-j) le
    rw [Nat.mul_sub,Nat.mul_sub] at diff
    have := Nat.mul_le_mul_left g low
    omega
  by_cases linear : g*k+g+(g-1) ≤ n
  · have hp : p=g := by unfold p; omega
    rw [hp]; omega
  have step := Nat.mul_le_mul_left p (show k+1≤j by omega)
  rw [Nat.mul_succ] at step
  unfold p at *
  omega

def caps (t M i : Nat) := (M-1)/t + if i<(M-1)%t then 1 else 0
def cost (t n g M : Nat) := count t (fun i => fee n g (caps t M i))

private theorem indicators (t r : Nat) :
    count t (fun i => if i<r then 1 else 0)=min t r := by
  induction t with
  | zero => simp [count]
  | succ t ih =>
    rw [count,ih]
    split <;> omega

theorem totalCaps (t M : Nat) (ht : 0<t) : count t (caps t M)=M-1 := by
  unfold caps
  rw [add,const,indicators,Nat.min_eq_right (Nat.le_of_lt (Nat.mod_lt _ ht))]
  exact Nat.div_add_mod _ _

theorem attained (t n g M : Nat) (ht : 0<t) :
    let k := (M-1)/t
    cost t n g M+price n g k*(M-1)=t*(fee n g k+price n g k*k) := by
  intro k
  have eq (i : Nat) : fee n g (caps t M i)+price n g k*(caps t M i)=
      fee n g k+price n g k*k := by
    change fee n g (k+if i<(M-1)%t then 1 else 0)+price n g k*
      (k+if i<(M-1)%t then 1 else 0)=_
    split
    · rw [Nat.mul_succ]
      unfold price fee
      rw [Nat.mul_succ g k]
      omega
    · rfl
  have e := congrArg (count t) (funext eq)
  rw [add,scale,totalCaps t M ht,const] at e
  exact e

theorem minimum (t n g M : Nat) (ht : 0<t) (c e : Nat → Nat)
    (fits : count t c<M) (paid : ∀ i, i<t → g-1≤e i ∧ n≤g*c i+e i) :
    cost t n g M ≤ count t e := by
  let k := (M-1)/t
  let p := price n g k
  have m := mono t (fun _ => fee n g k+p*k) (fun i => e i+p*c i) (by
    intro i hi
    have := paid i hi
    have h : fee n g (c i)≤e i := by unfold fee; omega
    exact Nat.le_trans (support _ _ _ _) (Nat.add_le_add_right h _))
  rw [const,add,scale] at m
  have e1 : cost t n g M+p*(M-1)=t*(fee n g k+p*k) := attained _ _ _ _ ht
  have := Nat.mul_le_mul_left p (show count t c≤M-1 by omega)
  omega

theorem construct (t n g D M : Nat) (ht : 0<t) (hp : 0<M) (hg : 0<g)
    (h : cost t n g M≤2*D) :
    Works t n D M (fun i x => min (x/g) (caps t M i)) (fun y => g*y+D) := by
  refine ChipFrontier.clippedProtocol t n g D M _ (fun i => fee n g (caps t M i)) hg ?_ h ?_
  · intro i _; simp only [fee]; omega
  · rw [totalCaps t M ht]; omega
#print axioms support
#print axioms attained
#print axioms minimum
#print axioms construct
end Balanced
