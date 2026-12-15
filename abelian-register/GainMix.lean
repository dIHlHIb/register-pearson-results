import GainStep
namespace RegisterLimit
def price (N h : Nat) (c : Int) := max ((h:Int)-1) ((N:Int) - c*h)
def cap (N : Nat) (q : Nat → Int) := max 0 (q N-q 0)
variable {N h k : Nat} {q : Nat → Int} {D A W : Int}

theorem ends (r : Band N q D A W) (ha : 0≤A) :
    (N:Int)*D - cap N q*A ≤ W := by
  have a := r N 0 (by omega) (by omega)
  have b := Int.mul_le_mul_of_nonneg_right (show q N-q 0 ≤ cap N q by unfold cap; omega) ha
  rw [Int.sub_mul] at b
  simp only [Int.natCast_zero,Int.zero_mul] at a
  omega

theorem blendArithmetic {c u v d : Int}
    (hu : (h:Int)≤u) (hv : v=max (h:Int) (u-c)) (hc : 0≤c)
    (hk : c≤k) (hl : 0≤d) (le : d≤D) (hw : (h:Int)*D ≤ W) (hw' : u*D-c*d ≤ W) :
    let z := min D ((k:Int)*d)
    u*(D-z) + v*z ≤ W := by
  dsimp
  rw [Int.mul_sub]
  have ck := Int.mul_le_mul_of_nonneg_right hk hl
  have cd := Int.mul_nonneg hc hl
  by_cases a : (k:Int)*d ≥ D
  · rw [Int.min_eq_left a]
    by_cases b : v=(h:Int)
    · rw [b]; omega
    have e : v = u-c := by omega
    rw [e,Int.sub_mul]
    have := Int.mul_le_mul_of_nonneg_left le hc
    omega
  rw [Int.min_eq_right (by omega : (k:Int)*d≤D)]
  by_cases b : v=u
  · rw [b]
    by_cases t : u=(h:Int)
    · rw [t]; omega
    have : c=0 := by omega
    rw [this,Int.zero_mul] at hw'
    omega
  have j := Int.mul_le_mul_of_nonneg_right (show v+1≤u by omega) (show 0≤(k:Int)*d by omega)
  rw [Int.add_mul,Int.one_mul] at j
  omega

theorem integerBlend (r : Band N q D A W) (hd : 0 < D)
    (ha : (h:Int)*D ≤ A) (hb : A ≤ (h:Int)*D+D)
    (hk : 1≤k) (hn : k*h ≤ N) (ht : N < (k+1)*h) :
    let z := min D ((k:Int)*(A-(h:Int)*D))
    price N h (cap N q)*(D-z) + price N (h+1) (cap N q)*z ≤ W := by
  let c := cap N q
  have hc : 0 ≤ c := by unfold c cap; omega
  have hp : 0 ≤ (h:Int)*D := Int.mul_nonneg (by omega) (by omega)
  have hk' : (k:Int)*h ≤ N := by rw [← Int.natCast_mul]; omega
  rw [Nat.succ_mul] at ht
  have ht' : (N:Int) < (k:Int)*h+h := by rw [← Int.natCast_mul]; omega
  by_cases small : c < k
  · have v := Int.mul_le_mul_of_nonneg_right (show c+1≤k by omega) (show 0≤(h:Int) by omega)
    rw [Int.add_mul,Int.one_mul] at v
    have a : price N h c = (N:Int)-c*h := by unfold price; omega
    have w : (h:Int)*D ≤ W := by
      by_cases w : W < (h:Int)*D
      · have := (narrowBand r hd ha w hk hn).1
        unfold c cap at small; omega
      omega
    have z := ends r (by omega : 0≤A)
    dsimp only
    apply blendArithmetic (h:=h) (c:=c) (k:=k) _ _ hc (by omega) (by omega) (by omega) w
    · change price N h c*D - c*(A-(h:Int)*D) ≤ W
      rw [a, Int.sub_mul,Int.mul_assoc,Int.mul_sub]
      unfold c; omega
    · change (h:Int) ≤ price N h c
      rw [a]; omega
    · change price N (h+1) c=max (h:Int) (price N h c-c)
      rw [a,price,Int.natCast_succ,Int.mul_add,Int.mul_one]
      omega
  have v := Int.mul_le_mul_of_nonneg_right (show (k:Int)≤c by omega) (show 0≤(h:Int) by omega)
  have a : price N h c=(h:Int)-1 := by unfold price; omega
  have a' : price N (h+1) c=(h:Int) := by
    rw [price,Int.natCast_succ,Int.mul_add,Int.mul_one]; omega
  let z := min D ((k:Int)*(A-(h:Int)*D))
  change price N h c*(D-z)+price N (h+1) c*z≤W
  rw [a,a',Int.sub_mul,Int.mul_sub,Int.one_mul]
  unfold z
  by_cases w : W < (h:Int)*D
  · have := (narrowBand r hd ha w hk hn).2
    omega
  omega

#print axioms integerBlend
end RegisterLimit
