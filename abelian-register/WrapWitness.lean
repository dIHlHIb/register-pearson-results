import GridConverse

/-! A zero-observation witness starting at the all-top input. The first
unit removed from any active quotient costs n%g+1 in real input value.
Subsequent units at that coordinate cost g each. -/
namespace WrapWitness
open Counting

private def mask (s i : Nat) := if i<s then 1 else 0

private theorem maskSum (t s : Nat) : count t (mask s)=min t s := by
  induction t with
  | zero => simp [count]
  | succ t ih =>
    rw [count,ih]
    unfold mask
    split <;> omega

private def fill (cap u i : Nat) := min cap (u-i*cap)

private theorem fillSum (t cap u : Nat) : count t (fill cap u)=min u (t*cap) := by
  induction t with
  | zero => simp [count]
  | succ t ih =>
    rw [count,ih,Nat.succ_mul]
    unfold fill
    omega

theorem necessary (t n D a g M : Nat) (ha : a≤t) (hg : 0<g) (gn : g≤n)
    (hp : 0<M) (d : Nat → Nat) (ok : DetUpper.Works t n D M (DetUpper.code a g) d) :
    let l := n/g
    let b := n%g+1
    let K := a*l
    let u := K%M
    t*n ≤ 2*D+(u*b+(u-min a u)*(g-b)) := by
  intro l b K u
  let s := min a u
  let r := u-s
  let F := fill (l-1) r
  let drop := fun i => mask s i + F i
  let x := fun i => if i<s then g*(l-(1+F i))+(g-1) else n
  let price := fun i => b*mask s i + g*F i
  have sl : s≤a := Nat.min_le_left _ _
  have st : s≤t := Nat.le_trans sl ha
  have su : s≤u := Nat.min_le_right _ _
  have suid : s+r=u := by unfold r; omega
  have one : 1≤l := (Nat.le_div_iff_mul_le hg).mpr (by simpa using gn)
  have uk : u≤a*l := Nat.mod_le K M
  have maxfill : r≤s*(l-1) := by
    by_cases joined : a≤u
    · have eq : s=a := Nat.min_eq_left joined
      rw [eq,Nat.mul_sub,Nat.mul_one]
      unfold r; rw [eq]; omega
    · have eq : s=u := Nat.min_eq_right (by omega)
      unfold r; rw [eq]; omega
  have fzero (i : Nat) (inactive : s≤i) : F i=0 := by
    have width := Nat.mul_le_mul_right (l-1) inactive
    have below : r≤i*(l-1) := Nat.le_trans maxfill width
    simp [F,fill,Nat.sub_eq_zero_of_le below]
  have fsum : count t F=r := by
    unfold F
    rw [fillSum,Nat.min_eq_left (Nat.le_trans maxfill (Nat.mul_le_mul_right _ st))]
  have msum : count t (mask s)=s := by rw [maskSum,Nat.min_eq_right st]
  have dropsum : count t drop=u := by
    unfold drop
    rw [Counting.add,msum,fsum,suid]
  have P : g*l+n%g=n := Nat.div_add_mod n g
  have bg : b≤g := Nat.succ_le_of_lt (Nat.mod_lt n hg)
  have point (i : Nat) : x i+price i=n := by
    by_cases h : i<s
    · have bound : F i≤l-1 := Nat.min_le_left _ _
      have partition : l-(1+F i)+(1+F i)=l := by omega
      have mul := congrArg (fun j => g*j) partition
      dsimp only at mul
      rw [Nat.mul_add,Nat.mul_add,Nat.mul_one] at mul
      simp only [x,price,mask,if_pos h,Nat.mul_one,b]
      omega
    · simp [x,price,mask,h,fzero i (by omega)]
  have fit (i : Nat) (_ : i<t) : x i≤n := by have := point i; omega
  have comp (i : Nat) : DetUpper.code a g i (x i)+drop i=l*mask a i := by
    by_cases h : i<s
    · have active : i<a := Nat.lt_of_lt_of_le h sl
      have bound : F i≤l-1 := Nat.min_le_left _ _
      simp only [DetUpper.code,if_pos active,x,if_pos h,drop,mask,Nat.mul_one,
        Nat.mul_add_div hg,Nat.div_eq_of_lt (by omega : g-1<g),Nat.add_zero]
      omega
    · have off : F i=0 := fzero i (by omega)
      by_cases active : i<a <;> simp [DetUpper.code,active,x,h,drop,mask,off,l]
  let encoded := fun i => DetUpper.code a g i (x i)
  have encAll : count t encoded + count t drop = K := by
    rw [← Counting.add]
    have id : (fun i => encoded i+drop i) = fun i => l*mask a i := funext comp
    rw [id,Counting.scale,maskSum,Nat.min_eq_right ha]
    exact Nat.mul_comm _ _
  have wrap : count t encoded % M=0 := by
    have eq := Nat.mod_add_div K M
    change u+M*(K/M)=K at eq
    have cc : count t encoded=M*(K/M) := by omega
    rw [cc,Nat.mul_mod_right]
  have vanish : count t (fun i => DetUpper.code a g i 0)=0 := by
    simp [DetUpper.code,Counting.const]
  have a0 := (ok (fun _ => 0) (fun _ _ => Nat.zero_le _) ).2
  change d (count t (fun i => DetUpper.code a g i 0)%M) ≤ count t (fun _ => 0)+D at a0
  rw [vanish,Nat.mod_eq_of_lt hp,Counting.const,Nat.mul_zero,Nat.zero_add] at a0
  have atx := (ok x fit).1
  change count t x ≤ d (count t encoded %M)+D at atx
  rw [wrap] at atx
  have cost : count t price=b*s+g*r := by
    unfold price
    rw [Counting.add,Counting.scale,Counting.scale,msum,fsum]
  have toteq : count t x + count t price = t*n := by
    rw [← Counting.add,funext point,Counting.const]
  have fees : b*s+g*r=u*b+r*(g-b) := by
    have eb : b+(g-b)=g := by omega
    calc
      b*s+g*r = s*b+r*(b+(g-b)) := by rw [eb,Nat.mul_comm s b,Nat.mul_comm r g]
      _ = (s+r)*b+r*(g-b) := by rw [Nat.mul_add r b (g-b),Nat.add_mul s r b,Nat.add_assoc]
      _ = _ := by rw [suid]
  change t*n ≤ 2*D+(u*b+r*(g-b))
  omega

#print axioms necessary
end WrapWitness
