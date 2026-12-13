import GridConverse
/-! Exact diameter of a residue class for common floor encodings.
The zero class has the largest diameter, even when the counter wraps. -/
namespace WrapCost
open Counting DetUpper

private theorem divMono {a b k : Nat} (h : a≤b) : a/k≤b/k := by
  cases k with
  | zero => simp
  | succ k => exact (Nat.le_div_iff_mul_le (Nat.zero_lt_succ k)).mpr (Nat.le_trans (Nat.div_mul_le_self a _) h)

private theorem singlePrice (n x g c : Nat) (hx : x≤n) (hg : 0<g)
    (lo : n%g+1≤c) (hi : c≤g) :
    x+c*(n/g) ≤ n+(c-(n%g+1))+c*(x/g) := by
  have fit := divMono hx (k:=g)
  by_cases endpt : x/g=n/g
  · rw [endpt]; omega
  have room : x/g+1 ≤ n/g := by omega
  have right := Nat.mul_le_mul_left g room
  rw [Nat.mul_add,Nat.mul_one] at right
  have mul := Nat.mul_le_mul_right (n/g-(x/g+1)) hi
  rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_add,Nat.mul_one,Nat.mul_add,Nat.mul_one] at mul
  have a := Nat.div_add_mod n g
  have b := Nat.div_add_mod x g
  have h := Nat.mod_lt x hg
  omega

private def flag (a i : Nat) := if i<a then 1 else 0
private theorem activeCount (t a : Nat) : count t (flag a) = min t a := by
  induction t with
  | zero => simp [count]
  | succ t ih =>
    rw [count,ih]
    unfold flag
    split <;> omega

private theorem totalPrice (t n a g c : Nat) (ha : a≤t) (hg : 0<g)
    (lo : n%g+1≤c) (hi : c≤g)
    (x : Nat → Nat) (hx : ∀ i, i<t → x i≤n) :
    count t x+c*(a*(n/g)) ≤ t*n+a*(c-(n%g+1))+
      c*count t (fun i => code a g i (x i)) := by
  have e := mono t (fun i => x i+(c*(n/g))*flag a i)
    (fun i => n+(c-(n%g+1))*flag a i+c*code a g i (x i)) (by
    intro i hit
    by_cases act : i<a
    · simpa [flag,code,act] using singlePrice n (x i) g c (hx i hit) hg lo hi
    · simpa [flag,code,act] using hx i hit)
  rw [add,scale,add,add,const,scale,scale,activeCount,Nat.min_eq_right ha,
    Nat.mul_comm (c-(n%g+1)) a, Nat.mul_assoc c (n/g) a,
    Nat.mul_comm (n/g) a] at e
  exact e

/-- Amount by which the largest ordinary sum at residue zero falls below tn. -/
def saved (n a g M : Nat) : Nat :=
  let b := n%g+1
  let u := (a*(n/g))%M
  u*b+(u-min a u)*(g-b)

theorem sufficient (t n D a g M : Nat) (ha : a≤t) (hg : 0<g)
    (budget : t*n ≤ 2*D+saved n a g M) :
    Works t n D M (code a g) (fun y => g*y+D) := by
  intro x hx
  let z := fun i => code a g i (x i)
  let Q := count t z
  let K := a*(n/g)
  let y := Q%M
  let u := K%M
  let b := n%g+1
  have bg : b≤g := Nat.mod_lt _ hg
  have size : Q≤K := by
    have cmp := mono t z (fun i => (n/g)*flag a i) (by
      intro i hi
      by_cases act : i<a
      · simpa [z,flag,code,act] using divMono (hx i hi) (k:=g)
      · simp [z,flag,code,act])
    rw [scale,activeCount,Nat.min_eq_right ha,Nat.mul_comm] at cmp
    exact cmp
  have balance : Q+u ≤ K+y := by
    have le := Nat.mul_le_mul_left M (divMono size (k:=M))
    have := Nat.mod_add_div K M
    have := Nat.mod_add_div Q M
    unfold u y
    omega
  have price (c : Nat) (lo : b≤c) (hi : c≤g) :
      count t x+c*u ≤ t*n+a*(c-b)+c*y := by
    have e : count t x+c*K ≤ t*n+a*(c-b)+c*Q := totalPrice t n a g c ha hg lo hi x hx
    have mul := Nat.mul_le_mul_left c balance
    rw [Nat.mul_add,Nat.mul_add] at mul
    omega
  have low : g*y ≤ count t x := by
    refine Nat.le_trans (Nat.mul_le_mul_left g (Nat.mod_le Q M)) ?_
    unfold Q
    rw [← scale]
    apply mono
    intro i _
    by_cases h : i<a
    · simpa [z,code,h] using Nat.mul_div_le (x i) g
    · simp [z,code,h]
  change count t x ≤ g*y+D+D ∧ g*y+D≤count t x+D
  refine ⟨?_,by omega⟩
  change t*n≤2*D+(u*b+(u-min a u)*(g-b)) at budget
  by_cases tiny : u≤a
  · rw [Nat.min_eq_right tiny,Nat.sub_self,Nat.zero_mul] at budget
    have p := price b (Nat.le_refl _) bg
    rw [Nat.sub_self,Nat.mul_zero,Nat.mul_comm b u] at p
    have := Nat.mul_le_mul_right y bg
    omega
  · rw [Nat.min_eq_left (by omega : a≤u),Nat.sub_mul,
      Nat.mul_sub u g b] at budget
    have p := price g bg (Nat.le_refl _)
    have l := Nat.mul_le_mul_left u bg
    have m := Nat.mul_le_mul_right (g-b) (show a≤u by omega)
    rw [Nat.mul_sub u] at m
    rw [Nat.mul_comm g u] at p
    omega
#print axioms sufficient
end WrapCost
