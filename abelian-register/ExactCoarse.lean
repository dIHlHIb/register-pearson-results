import LossFrontier
import ShiftTwo

/-! Sharp register order whenever the error budget can absorb the
    lower half of each symbol range. -/
namespace ExactCoarse
open Counting

private theorem localCover (n r : Nat) :
    n ≤ r+(n-n/2)*(n/(r+1)) := by
  let q := n/(r+1)
  have top : n < (q+1)*(r+1) :=
    (Nat.div_lt_iff_lt_mul (Nat.zero_lt_succ r)).mp (Nat.lt_succ_self q)
  change n ≤ r+(n-n/2)*q
  by_cases zero : q=0
  · rw [zero] at top ⊢; omega
  by_cases one : q=1
  · rw [one] at top ⊢; omega
  have positive : 0<q := Nat.pos_of_ne_zero zero
  have paid := Nat.mul_le_mul_left (n-n/2) (show 2 ≤ q by omega)
  omega

theorem capacity (t n D M : Nat) (good : Register.Feasible t n D M) :
    t*n ≤ 2*D+(n-n/2)*(M-1) := by
  obtain ⟨r,_,spent,cap⟩ := LossFrontier.certificate t n D M good
  have sum := mono t (fun _ => n) (fun i => r i+(n-n/2)*(n/(r i+1)))
    fun i _ => localCover n (r i)
  rw [const,add,scale] at sum
  exact Nat.le_trans sum (Nat.add_le_add spent (Nat.mul_le_mul_left _ cap))

private theorem ceil_le (R k j : Nat) (hk : 0<k) :
    (R+k-1)/k ≤ j ↔ R ≤ j*k := by
  have div := Nat.div_lt_iff_lt_mul (k:=k) (x:=R+k-1) (y:=j+1) hk
  rw [Nat.succ_mul] at div
  omega

/-- The minimum is attained by counting one threshold bit for each of
    exactly ceil((tn-2D)₊/ceil(n/2)) active positions. -/
theorem optimal (t n D : Nat) (_ht : 0<t) (hn : 0<n) (high : t*(n/2) ≤ 2*D) :
    Register.Optimal t n D ((t*n-2*D+(n-n/2)-1)/(n-n/2)+1) := by
  let k := n-n/2
  let g := n/2+1
  let R := t*n-2*D
  let a := (R+k-1)/k
  have kp : 0<k := by unfold k; omega
  have gp : 0<g := Nat.zero_lt_succ _
  have split : t*(n/2)+t*k=t*n := by
    rw [← Nat.mul_add, show n/2+k=n by unfold k; omega]
  have ha : a ≤ t := (ceil_le R k t kp).mpr (by unfold R; omega)
  have paid : R ≤ a*k := (ceil_le R k a kp).mp (Nat.le_refl _)
  have balance : a*(g-1)+(t-a)*n+a*k=t*n := by
    calc _ = a*((g-1)+k)+(t-a)*n := by rw [Nat.mul_add]; omega
         _ = a*n+(t-a)*n := by rw [show g-1+k=n by unfold g k; omega]
         _ = _ := by rw [← Nat.add_mul,show a+(t-a)=t by omega]
  have err : a*(g-1)+(t-a)*n ≤ 2*D := by unfold R at paid; omega
  have one : n/g=1 := by
    have upper : n/g < 2 := (Nat.div_lt_iff_lt_mul gp).mpr (by unfold g; omega)
    have lower : 1 ≤ n/g := (Nat.le_div_iff_mul_le gp).mpr (by unfold g; omega)
    omega
  change Register.Optimal t n D (a+1)
  constructor
  · apply Register.implements
    refine ⟨Nat.zero_lt_succ _, DetUpper.code a g,
      fun y => g*y + (a*(g-1)+(t-a)*n)/2, ?_⟩
    have p := DetUpper.floor_protocol t n D a g ha gp err
    rwa [one,Nat.mul_one] at p
  · intro M good
    have bound := capacity t n D M good
    have least : a ≤ M-1 := (ceil_le R k (M-1) kp).mpr (by
      unfold R k; rw [Nat.mul_comm (M-1)]; omega)
    have pos := Register.nonempty good
    omega

/-- The certificate required by the dyadic implementation follows from
    feasibility of the competing finite abelian group itself. -/
theorem hardware (t n D M w : Nat) (ht : 0<t) (h : Register.Feasible t n D M) (fits : M ≤ 2^w) :
    ∃ a r, a ≤ t ∧ a*(n >>> r) < 2^(w+2) ∧
      DetUpper.Works t n D (2^(w+2)) (Shift.encode a r) (Shift.decode t n a r) :=
  ShiftTwo.hardware t n D M w ht h fits (LossFrontier.certificate t n D M h)

#print axioms capacity
#print axioms optimal
#print axioms hardware
end ExactCoarse
