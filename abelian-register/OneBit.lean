import TwoBit
import LossFrontier
import FactorTwo

/-! A single uniform active grid achieves the optimal register width
up to one bit, even against arbitrary position-dependent encoders. -/
namespace OneBit
open Register RegisterLower Counting TwoBit

private theorem localTiny (n r : Nat) :
    2*(n-1) ≤ 2*(n/(r+1)) + (n-1)*r := by
  by_cases small : r<2
  · have : r=0 ∨ r=1 := by omega
    rcases this with rfl|rfl <;> simp <;> omega
  · have := Nat.mul_le_mul_left (n-1) (show 2 ≤ r by omega)
    rw [Nat.mul_comm (n-1) 2] at this
    omega

theorem tiny (t n D M : Nat) (h : Feasible t n D M) (hn : 2≤n) (small : 2*D<t) :
    (t-2*D/n)*n+1 ≤ 2*M := by
  obtain ⟨r,_,spend,cap⟩ := LossFrontier.certificate t n D M h
  have v := Counting.mono t _ _ (fun i _ => localTiny n (r i))
  rw [Counting.const,Counting.add,scale,scale] at v
  have le := Nat.mul_le_mul_left (n-1) spend
  rw [Nat.mul_left_comm t 2, Nat.mul_sub, Nat.mul_one] at v
  rw [Nat.sub_mul n 1 (2*D),Nat.one_mul,Nat.mul_comm n (2*D)] at le
  have pay := Nat.mod_add_div (2*D) n
  have rem := Nat.mod_lt (2*D) (by omega : 0<n)
  rw [Nat.mul_comm n] at pay
  have z := Nat.mul_le_mul_left (n-2) (show 2*D+1≤t by omega)
  rw [Nat.mul_add,Nat.mul_one,Nat.sub_mul,Nat.sub_mul,Nat.mul_comm n,
    Nat.mul_comm n t] at z
  rw [Nat.sub_mul]
  have p := nonempty h
  have extra := Nat.mul_le_mul_left t hn
  rw [Nat.mul_comm t 2] at extra
  have extra2 := Nat.mul_le_mul_left (2*D) hn
  rw [Nat.mul_comm (2*D) 2] at extra2
  omega

theorem fineGrid (t n D M g : Nat) (h : Feasible t n D M)
    (gp : 2≤g) (next : 2*D<t*g) (small : 4*D ≤ t*n) :
    t*(n/g)+1 ≤ 2*M := by
  have pos := nonempty h
  let l := n/g
  change t*l+1 ≤ 2*M
  by_cases low : l<2
  · by_cases nz : n=0
    · simp [l,nz]; omega
    have u := (cover h).1
    rw [Nat.mul_comm n] at u
    have b : t ≤ 2*(M-1) := by
      apply Nat.le_of_mul_le_mul_right _ (show 0<n by omega)
      rw [Nat.mul_assoc]
      omega
    have z := Nat.mul_le_mul_left t (show l ≤ 1 by omega)
    rw [Nat.mul_one] at z
    omega
  obtain ⟨r,_,spend,cap⟩ := LossFrontier.certificate t n D M h
  have localBound (i : Nat) : 2*g*l ≤ 2*g*(n/(r i+1))+l*r i := by
    have p := FactorTwo.point g l (r i) gp (by omega)
    have cut : l*g ≤ n := Nat.div_mul_le_self _ _
    have le : l*g/(r i+1) ≤ n/(r i+1) :=
      (Nat.le_div_iff_mul_le (Nat.zero_lt_succ _)).mpr
        (Nat.le_trans (Nat.div_mul_le_self _ _) cut)
    exact Nat.le_trans p (Nat.add_le_add_right (Nat.mul_le_mul_left _ le) _)
  have s := Counting.mono t _ _ (fun i _ => localBound i)
  rw [Counting.const,Counting.add,scale,scale] at s
  have est := Nat.mul_le_mul_left l (show count t r ≤ t*g by omega)
  have c := Nat.mul_le_mul_left (2*g) cap
  rw [show t*(2*g*l) = 2*(g*(t*l)) by ac_rfl] at s
  rw [show l*(t*g) = g*(t*l) by ac_rfl] at est
  rw [Nat.mul_assoc,Nat.mul_assoc] at c
  rw [Nat.mul_assoc 2 g] at s
  have goal : t*l ≤ 2*(M-1) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<g by omega)
    rw [Nat.mul_left_comm g 2]
    omega
  omega

theorem universal (t n D : Nat) (ht : 0<t) :
    ∃ k, Grid t n D k ∧ Feasible t n D k ∧
      ∀ M, Feasible t n D M → k ≤ 2*M := by
  suffices ∃ k, Grid t n D k ∧ ∀ M, Feasible t n D M → k ≤ 2*M by
    obtain ⟨k,h,g⟩ := this
    exact ⟨k,h,implements (toCyclic h),g⟩
  by_cases trivial : t*n ≤ 2*D
  · refine ⟨_,grid t n D 0 1 (by omega) (by omega) (by simpa),?_⟩
    intro M h
    have := nonempty h
    simp; omega
  by_cases large : t*n ≤ 4*D
  · exact coarse t n D large (by omega)
  by_cases tinyGap : 2*D<t
  · have pn : 0<n := by by_cases h : n=0; simp [h] at trivial; omega
    have paid := Nat.div_mul_le_self (2*D) n
    have le : 2*D/n ≤ t := by
      have h := Nat.mul_le_mul_left (2*D/n) pn
      rw [Nat.mul_one] at h
      omega
    refine ⟨_,grid t n D (t-2*D/n) 1 (Nat.sub_le _ _) (by omega)
      (by simpa [show t-(t-2*D/n)=2*D/n from Nat.sub_sub_self le] using paid),?_⟩
    intro M h
    rw [Nat.div_one]
    by_cases one : n=1
    · subst n
      have v := (cover h).1
      have := nonempty h
      simp at *
      omega
    exact tiny t n D M h (by omega) tinyGap
  let g := 2*D/t+1
  have gp : 2≤g := by
    have one := (Nat.le_div_iff_mul_le ht).mpr (show 1*t ≤ 2*D by omega)
    unfold g
    omega
  have paid := Nat.mul_div_le (2*D) t
  have nxt : 2*D<t*g := by
    have := Nat.div_add_mod (2*D) t
    have := Nat.mod_lt (2*D) ht
    unfold g
    rw [Nat.mul_add,Nat.mul_one]
    omega
  refine ⟨_,grid t n D t g (by omega) (by omega) (by simpa [g] using paid),?_⟩
  exact fun M h => fineGrid t n D M g h gp nxt (by omega)

theorem hardware (t n D M w : Nat) (ht : 0<t) (h : Feasible t n D M) (lim : M ≤ 2^w) :
    ∃ a g, a ≤ t ∧ 0<g ∧ a*(n/g) < 2^(w+1) ∧
      DetUpper.Works t n D (2^(w+1)) (DetUpper.code a g)
        (fun y => g*y+(a*(g-1)+(t-a)*n)/2) := by
  obtain ⟨k,⟨_,a,g,ha,hg,rfl,_,ok⟩,_,sim⟩ := universal t n D ht
  have e : a*(n/g)+1 ≤ 2^(w+1) := by
    rw [Nat.pow_succ,Nat.mul_comm (2^w) 2]
    exact Nat.le_trans (sim M h) (Nat.mul_le_mul_left 2 lim)
  exact ⟨a,g,ha,hg,by omega,ok _ e⟩

#print axioms tiny
#print axioms fineGrid
#print axioms universal
#print axioms hardware
end OneBit

