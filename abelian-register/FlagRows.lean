import LayoutGap
namespace RegisterLimit
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero cancel)
open Slope (mul mul_add cancelR delta delta_spec delta_eq)
variable {G : Type} [Group G] {S : G → Prop} {u j k : Nat} {g x y : G}
variable {r l w : List (Nat → G)} {N E n D : Nat} {f : Nat → G}

open RegisterLower (Code msg accum Fits extend extend_msg)
open Counting (count)
variable {t m : Nat}

variable {h c u r B : Nat} {x : Nat → Nat} {H : Type} [Group H]

def selectBit (h c u a : Nat) := if u≤min (a/h) c then 1 else 0
def digit (h c u r i a : Nat) :=
  min (a/h) c - if i<r then u*selectBit h c u a else 0

theorem digitLaw (fit : c<2*u) (a : Nat) :
    min (a/h) c=(min (a/h) c-u*selectBit h c u a)+u*selectBit h c u a ∧
    min (a/h) c-u*selectBit h c u a<u := by
  have := Nat.zero_le (a/h)
  unfold selectBit
  split <;> simp only [Nat.mul_one,Nat.mul_zero] <;> omega

theorem digitTotal (fit : c<2*u) (x : Nat → Nat) (t r : Nat) :
    count t (fun i => min (x i/h) c)=count t (fun i => digit h c u r i (x i))+
      u*count (min r t) (fun i => selectBit h c u (x i)) ∧
    count t (fun i => digit h c u r i (x i))≤(u-1)*min r t+c*(t-r) := by
  induction t with
  | zero => simp [count]
  | succ t ih =>
    have a := digitLaw (h:=h) fit (x t)
    by_cases j : t<r
    · rw [Nat.min_eq_right (by omega : t≤r),Nat.sub_eq_zero_of_le (by omega : t≤r)] at ih
      rw [Nat.min_eq_right j,Nat.sub_eq_zero_of_le j]
      simp only [count,digit,if_pos j,Nat.mul_add,Nat.mul_succ] at ih ⊢
      omega
    rw [Nat.min_eq_left (by omega : r≤t)] at ih
    rw [Nat.min_eq_left (by omega : r≤t+1),show t+1-r=t-r+1 by omega,Nat.mul_succ]
    simp only [count,digit,if_neg j,Nat.sub_zero] at ih ⊢
    omega

theorem capCost (hp : 0<h) (a : h≤B+1) (b : N≤c*h+B) (hx : Fits t N x) :
    count t (fun i => min (x i/h) c)*h≤count t x ∧
    count t x≤count t (fun i => min (x i/h) c)*h+B*t := by
  induction t with
  | zero => simp [count]
  | succ t ih =>
    obtain ⟨z,p,q⟩ := encodeOne (hx t (by omega)) hp (show 0≤(c:Int) by omega)
    rw [rowCode,Int.toNat_ofNat] at p q
    rw [price,←Int.natCast_mul (a:=c)] at q
    have := ih (fun i j => hx i (by omega))
    rw [count,count,Nat.add_mul,Nat.mul_succ];omega

end RegisterLimit
