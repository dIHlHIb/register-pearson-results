import UniversalFar
namespace TripleSearch.Universal
open BlockError Coherent CorrelationKernel MarginRaw PatternBound Trace

/-- Sliding energy potential. The two copies of the short-piece cost
can be covered by one local norm bound and the drop in potential. -/
theorem shortPrice (x : Seq) (n L : Nat) (P : Int) (small : n≤L)
    (budget : energy x (L+L)≤P) :
    2*energy x n + energy (shift x n) L ≤ P+energy x L := by
  have a := full x n (L-n)
  rw [Nat.add_sub_of_le small] at a
  have b := full (shift x n) (L-n) n
  rw [move,Nat.add_sub_of_le small,Nat.sub_add_cancel small] at b
  have z : energy x n≤energy x L := by
    have h : 0≤energy (shift x n) (L-n) := energyPos _ _
    omega
  have c : energy (shift x L) n≤energy (shift x L) L := by
    have v := full (shift x L) n (L-n)
    rw [Nat.add_sub_of_le small] at v
    have h : 0≤energy (shift (shift x L) n) (L-n) := energyPos _ _
    omega
  rw [full x L L] at budget
  omega

structure Limits (x : Seq) (L : Nat) (P A T : Int) : Prop where
  zero : 0≤A
  tail : 0≤T
  price : 48*(A*A)≤(L:Int)*T
  small : ∀ i, energy (shift x i) (L+L)≤P
  sums : ∀ i n, mag (total n (shift x i))≤A

variable {x : Seq} {L : Nat} {P A T : Int}

theorem Limits.moveBy (c : Limits x L P A T) (n : Nat) :
    Limits (shift x n) L P A T :=
  ⟨c.zero,c.tail,c.price,fun i => by rw [move];apply c.small,
    fun i m => by rw [move];apply c.sums⟩

theorem Limits.fee (c : Limits x L P A T) (n : Nat) :
    energy (shift x n) L≤P := by
  have h := c.small n
  rw [full] at h
  have : 0≤energy (shift (shift x n) L) L := energyPos _ _
  omega

def cost (x : Seq) (n k L : Nat) (P T : Int) :=
  k*(P+2*T)+energy x L-energy (shift x n) L

theorem Limits.nonneg (c : Limits x L P A T) :
    0≤P := Int.le_trans (energyPos _ _) (c.fee 0)

theorem Limits.atom (c : Limits x L P A T) (n : Nat) :
    0≤cost x n 1 L P T := by
  have := c.fee n
  have : 0≤energy x L := energyPos _ _
  have := c.tail
  simp only [cost,Int.natCast_one,Int.one_mul]
  omega

theorem charge (c : Limits x L P A T) (y : Seq) (n : Nat) (a d : Int)
    (aff : ∀ i, i<n → y i=a+i*d) :
    2*(inner x y n*inner x y n)≤cost x n 1 L P T*energy y n := by
  simp only [cost,Int.natCast_one,Int.one_mul]
  by_cases h : n≤L
  · have z := c.small 0
    rw [start] at z
    have b := shortPrice x n L P h z
    have f := c.tail
    have u := Int.mul_le_mul_of_nonneg_left (cs x y n) (show (0:Int)≤2 by decide)
    rw [←Int.mul_assoc 2 (energy x n)] at u
    exact Int.le_trans u (Int.mul_le_mul_of_nonneg_right (by omega) (energyPos n y))
  cases n with
  | zero => omega
  | succ n =>
    have b := c.fee (n+1)
    have f : 0≤energy x L := energyPos _ _
    have p := Int.le_trans c.price (Int.mul_le_mul_of_nonneg_right
      (show (L:Int)≤((n+1:Nat):Int) by omega) c.tail)
    have t := c.sums 0
    rw [start] at t
    have u := Int.mul_le_mul_of_nonneg_left (tailPrice x y n a d A T c.zero aff t p)
      (show (0:Int)≤2 by decide)
    rw [←Int.mul_assoc 2 T] at u
    exact Int.le_trans u (Int.mul_le_mul_of_nonneg_right (by omega) (energyPos (n+1) y))

#print axioms shortPrice
#print axioms charge
end TripleSearch.Universal
