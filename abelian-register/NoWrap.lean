import WrapWitness
import WrapCost

/-! Changing the active count and doubling the divisor can eliminate
all modular wraparound, without changing the modulus or error budget. -/
namespace NoWrap
open DetUpper

theorem fixed (t n D a g M : Nat) (ha : a≤t) (hg : 0<g) (gn : g≤n) (hp : 0<M) :
    (∃ d, Works t n D M (code a g) d) ↔ t*n ≤ 2*D+WrapCost.saved n a g M := by
  constructor
  · rintro ⟨d,ok⟩
    exact WrapWitness.necessary _ _ _ _ _ _ ha hg gn hp d ok
  · exact fun h => ⟨_,WrapCost.sufficient _ _ _ _ _ _ ha hg h⟩

/-- The new scheme has enough savings even if the last bin is short.
Only the number of full bins is needed in this combinatorial lemma. -/
theorem chooseStep (a l u : Nat) (hl : 1≤l) (small : 2*u≤a*l) :
    ∃ c r, c≤a ∧ c≤u ∧ 2^r≤l ∧ c*(l/2^r)≤u ∧ u≤c*(l-2^r+1) := by
  let k := l.log2
  have lo : 2^k ≤ l := Nat.log2_self_le (by omega : l≠0)
  have hi : l < 2^(k+1) := Nat.lt_log2_self
  rw [Nat.pow_succ] at hi
  have one : l/2^k≤1 := by
    have h : l/2^k<2 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)).mpr (by omega)
    omega
  by_cases low : u≤a
  · have e := Nat.mul_le_mul_left u one
    have f := Nat.mul_le_mul_left u (show 1≤l-2^k+1 by omega)
    exact ⟨u,k,low,by omega,lo,by omega,by omega⟩
  by_cases cap : u≤a*(l-2^k+1)
  · have e := Nat.mul_le_mul_left a one
    exact ⟨a,k,by omega,by omega,lo,by omega,cap⟩
  have big : 4≤l := by
    by_cases h : 3<l
    · omega
    have e := Nat.mul_le_mul_left a (show l≤3 by omega)
    by_cases l3 : l=3
    · have kk : k=1 := by
        by_cases smallk : k≤1
        · by_cases zero : k=0
          · simp [zero] at hi; omega
          · omega
        · have too := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (show 2≤k by omega)
          omega
      rw [kk] at cap
      have v := Nat.mul_le_mul_left a (show 2≤l-2^1+1 by omega)
      omega
    · have f := Nat.mul_le_mul_left a (show l≤2 by omega)
      omega
  have kk : 2≤k := by
    by_cases lt : k<2
    · have u2 := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (show k≤1 by omega)
      omega
    · omega
  let r := k-1
  let j := 2^r
  have eq : 2^k=j*2 := by unfold j; rw [← Nat.pow_succ, show r.succ=k by unfold r; omega]
  rw [eq] at lo hi cap
  have large : 2≤j := Nat.pow_le_pow_right (show 0<2 by omega) (show 1≤r by unfold r; omega)
  have jl : j≤l := by omega
  have top : l/j<4 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
  have save : u≤a*(l-j+1) := by
    have e := Nat.mul_le_mul_left a (show l≤(l-j+1)*2 by omega)
    rw [← Nat.mul_assoc] at e
    omega
  by_cases fits : a*(l/j)≤u
  · exact ⟨a,r,by omega,by omega,jl,fits,save⟩
  have q : l/j≤2 := by
    apply Nat.le_of_not_gt
    intro high
    have trip := (Nat.le_div_iff_mul_le (by omega : 0<j)).mp (show 3≤l/j by omega)
    have e := Nat.mul_le_mul_left a (show l/j≤l-j*2+1 by omega)
    omega
  have ap : 1≤a := by
    apply Nat.le_of_not_gt
    intro h
    rw [show a=0 by omega,Nat.zero_mul] at small
    omega
  have a2 := Nat.mul_le_mul_left a q
  have units := Nat.mul_le_mul_left (u/2) q
  have fee := Nat.mul_le_mul_left (u/2) (show 3≤l-j+1 by omega)
  unfold j at units fee
  exact ⟨u/2,r,by omega,by omega,jl,by omega,by omega⟩

#print axioms fixed
#print axioms chooseStep
private theorem saving (n g a c u j : Nat) (hg : 0<g) (step : j≤n/g)
    (ca : c≤a) (cu : c≤u) (gain : u≤c*(n/g-j+1)) :
    u*(n%g+1)+(u-min a u)*(g-(n%g+1)) ≤ c*(n+1-g*j) := by
  let b := n%g+1
  have bg : b≤g := Nat.mod_lt _ hg
  have asc := Nat.mul_le_mul_right (g-b) (show u-min a u≤u-c by omega)
  have diff : n+1-g*j=b+(n/g-j)*g := by
    rw [Nat.sub_mul,Nat.mul_comm (n/g),Nat.mul_comm j]
    have := Nat.mul_le_mul_left g step
    have := Nat.div_add_mod n g
    unfold b; omega
  rw [Nat.mul_add,Nat.mul_one] at gain
  have wide := Nat.mul_le_mul_right g (show u-c ≤ c*(n/g-j) by omega)
  have id : u*b+(u-c)*(g-b)=c*b+(u-c)*g := by
    have eq := Nat.mul_add (u-c) b (g-b)
    rw [show b+(g-b)=g by omega,Nat.sub_mul u c b] at eq
    have := Nat.mul_le_mul_right b cu
    omega
  change u*b+(u-min a u)*(g-b) ≤ _
  rw [diff,Nat.mul_add c,← Nat.mul_assoc]
  omega

private theorem reform (t n D a g : Nat) (ha : a≤t) (hg : 0<g) (gn : g≤n)
    (budget : t*n ≤ 2*D+a*(n+1-g)) :
    a*(g-1)+(t-a)*n ≤ 2*D := by
  have e : a*(g-1)+a*(n+1-g)=a*n := by
    rw [← Nat.mul_add,show g-1+(n+1-g)=n by omega]
  have := Nat.mul_le_mul_right n ha
  rw [Nat.sub_mul]
  omega

/-- The divisor is multiplied only by a power of two. Active inputs
can only be removed. No loss in either tolerance or state count. -/
theorem eliminate (t n D a g M : Nat) (ha : a≤t) (hg : 0<g) (gn : g≤n) (hp : 0<M)
    (d : Nat → Nat) (ok : Works t n D M (code a g) d) :
    ∃ c r, c≤a ∧ g*2^r≤n ∧ c*(n/(g*2^r))<M ∧
      c*(g*2^r-1)+(t-c)*n≤2*D := by
  let l := n/g
  let K := a*l
  let u := K%M
  have hl : 1≤l := (Nat.le_div_iff_mul_le hg).mpr (by omega)
  have budget : t*n ≤ 2*D+(u*(n%g+1)+(u-min a u)*(g-(n%g+1))) :=
    WrapWitness.necessary _ _ _ _ _ _ ha hg gn hp d ok
  have rem : u<M := Nat.mod_lt _ hp
  have choice : ∃ c r, c≤a ∧ c≤u ∧ 2^r≤l ∧ c*(l/2^r)≤u ∧ u≤c*(l-2^r+1) := by
    by_cases fits : K<M
    · have eq : u=a*l := Nat.mod_eq_of_lt fits
      have h := Nat.mul_le_mul_left a hl
      refine ⟨a,0,by omega,by omega,hl,by simp [eq],?_⟩
      rw [Nat.pow_zero,Nat.sub_add_cancel hl,eq]
      exact Nat.le_refl _
    · have pos : 1≤K/M := (Nat.le_div_iff_mul_le hp).mpr (by omega)
      have high := Nat.mul_le_mul_left M pos
      have split : u+M*(K/M)=K := Nat.mod_add_div K M
      exact chooseStep a l u hl (by change 2*u≤K; omega)
  obtain ⟨c,r,ca,cu,step,fit,gain⟩ := choice
  have small : g*2^r≤n := by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hg).mp step
  refine ⟨c,r,ca,small,?_,?_⟩
  · rw [← Nat.div_div_eq_div_mul]
    exact Nat.lt_of_le_of_lt fit rem
  · apply reform _ _ _ _ _ (Nat.le_trans ca ha) (Nat.mul_pos hg (Nat.two_pow_pos r)) small
    have h := saving n g a c u (2^r) hg step ca cu gain
    omega

#print axioms eliminate

/-- Applies in particular to all positive divisors, or only powers of two.
The zero-information case includes n=0 and divisors larger than n. -/
theorem characterize (t n D M : Nat) (hp : 0<M) (allowed : Nat → Prop)
    (one : allowed 1) (closed : ∀ g r, allowed g → allowed (g*2^r)) :
    (∃ a g d, a≤t ∧ 0<g ∧ allowed g ∧ Works t n D M (code a g) d) ↔
    ∃ a g, a≤t ∧ 0<g ∧ allowed g ∧ a*(n/g)<M ∧ a*(g-1)+(t-a)*n≤2*D := by
  constructor
  · rintro ⟨a,g,d,ha,hg,ok,good⟩
    by_cases gn : g≤n
    · obtain ⟨c,r,ca,_,fit,pay⟩ := eliminate _ _ _ _ _ _ ha hg gn hp d good
      exact ⟨c,g*2^r,Nat.le_trans ca ha,Nat.mul_pos hg (Nat.two_pow_pos _),
        closed g r ok,fit,pay⟩
    · have diff := (good (fun _ => n) (fun _ _ => Nat.le_refl _)).1
      have base := (good (fun _ => 0) (fun _ _ => Nat.zero_le _)).2
      simp [Counting.const,code,Nat.div_eq_of_lt (show n<g by omega)] at diff base
      exact ⟨0,1,Nat.zero_le _,Nat.zero_lt_succ _,one,by omega,by simp; omega⟩
  · rintro ⟨a,g,ha,hg,ok,fit,pay⟩
    exact ⟨a,g,_,ha,hg,ok,padded_protocol _ _ _ _ _ ha hg pay M fit⟩

theorem shifts (t n D M : Nat) (hp : 0<M) :
    (∃ a r d, a≤t ∧ Works t n D M (code a (2^r)) d) ↔
    ∃ a r, a≤t ∧ a*(n/2^r)<M ∧ a*(2^r-1)+(t-a)*n≤2*D := by
  constructor
  · rintro ⟨a,r,d,ha,ok⟩
    have p := characterize t n D M hp (fun g => ∃ s : Nat, g=2^s) ⟨0,rfl⟩
      (by rintro g s ⟨j,rfl⟩; exact ⟨j+s,(Nat.pow_add _ _ _).symm⟩)
    obtain ⟨c,g,hc,_,⟨s,rfl⟩,fit,pay⟩ :=
      p.mp ⟨a,_,d,ha,Nat.two_pow_pos r,⟨r,rfl⟩,ok⟩
    exact ⟨c,s,hc,fit,pay⟩
  · rintro ⟨a,r,ha,fit,pay⟩
    exact ⟨a,r,_,ha,padded_protocol _ _ _ _ _ ha (Nat.two_pow_pos r) pay M fit⟩
#print axioms characterize
#print axioms shifts
end NoWrap
