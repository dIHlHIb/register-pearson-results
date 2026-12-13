import CorrelationKernel
import SparseReadout

/-! Coarse convolution of cubic moments. Only two neighbouring
    bucket diagonals can disagree with the exact truncated kernel. -/
namespace BucketTail

def poly (z : Int) : Int := z*z*z-z
def val (k i j : Nat) : Int := if i+j≤k then poly ((k:Int)-i-j) else 0
def approx (h k i j : Nat) : Int :=
  if i/h+j/h<k/h then poly ((k:Int)-i-j) else 0
def fee (h k i j : Nat) : Nat :=
  if i/h+j/h≤k/h ∧ k/h≤i/h+j/h+1 then 1 else 0

theorem shifted (u i j : Nat) :
    val (u+2) i j=(if i+j≤u then SparseReadout.cubic (u-(i+j)) else 0) := by
  by_cases old : i+j≤u
  · rw [val,if_pos (by omega),if_pos old]
    let t : Int := ↑(u-(i+j))
    have eq : (↑(u+2):Int)-i-j=t+2 := by unfold t; omega
    rw [eq]
    change (t+2)*(t+2)*(t+2)-(t+2)=(t+1)*(t+2)*(t+3)
    simp only [Int.mul_add,Int.add_mul,Int.one_mul,Int.mul_one]
    simp only [Int.mul_comm,Int.mul_assoc,Int.mul_left_comm]
    simp only [←Int.mul_assoc]
    omega
  · rw [if_neg old,val]
    split
    · have alt : ((↑(u+2):Int)-i-j)=0 ∨ ((↑(u+2):Int)-i-j)=1 := by omega
      rcases alt with a|a <;> rw [a] <;> decide
    · rfl

private theorem polyNat (n h : Nat) (lt : n<h) :
    (poly (n:Int)).natAbs≤h*(h-1)*(h-2) := by
  cases n with
  | zero => simp [poly]
  | succ m =>
    have eq : poly ((m+1:Nat):Int)=(((m+2)*(m+1)*m:Nat):Int) := by
      simp only [poly,Int.natCast_mul,Int.natCast_add,Int.natCast_succ,Int.natCast_zero,
        Int.mul_add,Int.add_mul,Int.one_mul,Int.mul_one]
      simp only [Int.mul_comm,Int.mul_assoc,Int.mul_left_comm]
      simp only [←Int.mul_assoc]
      omega
    rw [eq]
    change (m+2)*(m+1)*m≤_
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)

theorem polyBound (z : Int) (h : Nat) (lt : z.natAbs<h) :
    (poly z).natAbs≤h*(h-1)*(h-2) := by
  by_cases pos : 0≤z
  · obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le pos
    exact polyNat n h lt
  · have hz : -z=((z.natAbs:Int)) := by omega
    have neg : poly (-z)= -poly z := by
      unfold poly
      rw [Int.neg_mul_neg,Int.mul_neg]
      omega
    have := polyNat z.natAbs h lt
    rwa [←hz,neg,Int.natAbs_neg] at this

private theorem splitPos (h i : Nat) (hp : 0<h) :
    i/h*h≤i ∧ i<i/h*h+h := by
  have r := Nat.mod_lt i hp
  have d := Nat.div_add_mod i h
  rw [Nat.mul_comm] at d
  omega

theorem mismatch (h k i j : Nat) (hp : 0<h)
    (diff : val k i j ≠ approx h k i j) :
    fee h k i j=1 ∧ ((k:Int)-i-j).natAbs<h := by
  have a := splitPos h i hp
  have b := splitPos h j hp
  have c := splitPos h k hp
  have less (lt : i/h+j/h<k/h) : i/h*h+j/h*h+h≤k/h*h := by
    have := Nat.mul_le_mul_right h lt
    rwa [Nat.succ_mul,Nat.add_mul] at this
  have low (lt : k/h<i/h+j/h) : k/h*h+h≤i/h*h+j/h*h := by
    have := Nat.mul_le_mul_right h lt
    rwa [Nat.succ_mul,Nat.add_mul] at this
  have gap (lt : i/h+j/h+1<k/h) : i/h*h+j/h*h+h+h≤k/h*h := by
    have := Nat.mul_le_mul_right h lt
    rwa [Nat.succ_mul,Nat.succ_mul,Nat.add_mul] at this
  by_cases yes : i+j≤k
  · have early : k/h≤i/h+j/h := Nat.le_of_not_gt (fun gt => diff (by
      simp only [val,approx,if_pos yes,if_pos gt]))
    have late : i/h+j/h≤k/h := Nat.le_of_not_gt (fun gt => by have := low gt; omega)
    have eq : k/h*h=i/h*h+j/h*h := by rw [Nat.le_antisymm early late,Nat.add_mul]
    exact ⟨if_pos (by omega),by omega⟩
  · have toLeft : i/h+j/h<k/h := Nat.lt_of_not_ge (fun ge => diff (by
      simp only [val,approx,if_neg yes,if_neg (Nat.not_lt_of_ge ge)]))
    have near : k/h≤i/h+j/h+1 := Nat.le_of_not_gt (fun gt => by have := gap gt; omega)
    have := less toLeft
    exact ⟨if_pos (by omega),by omega⟩

theorem single (h k i j : Nat) (hp : 0<h) :
    (val k i j-approx h k i j).natAbs≤fee h k i j*(h*(h-1)*(h-2)) := by
  by_cases same : val k i j=approx h k i j
  · simp [same]
  obtain ⟨charge,age⟩ := mismatch h k i j hp same
  rw [charge,Nat.one_mul]
  have bound := polyBound _ _ age
  unfold val approx
  split <;> split <;> simp [bound]

abbrev Event := Nat × Int

def weighted (f : Nat → Nat → Int) (xs ys : List Event) : Int :=
  (xs.map (fun x => (ys.map (fun y => x.2*y.2*f x.1 y.1)).sum)).sum

def mass (h k : Nat) (xs ys : List Event) : Nat :=
  (xs.map (fun x => (ys.map (fun y => x.2.natAbs*y.2.natAbs*fee h k x.1 y.1)).sum)).sum

private theorem sumBound (xs : List Event) (f g : Event → Int) (w : Event → Nat) (B : Nat)
    (each : ∀ x, (f x-g x).natAbs≤w x*B) :
    ((xs.map f).sum-(xs.map g).sum).natAbs≤(xs.map w).sum*B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,Nat.add_mul]
    rw [show f x+(xs.map f).sum-(g x+(xs.map g).sum)=
      (f x-g x)+((xs.map f).sum-(xs.map g).sum) by omega]
    exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add (each x) ih)

theorem aggregate (h k : Nat) (xs ys : List Event) (hp : 0<h) :
    (weighted (val k) xs ys-weighted (approx h k) xs ys).natAbs≤
      mass h k xs ys*(h*(h-1)*(h-2)) := by
  unfold weighted mass
  apply sumBound
  intro x
  apply sumBound
  intro y
  rw [←Int.mul_sub,Int.natAbs_mul,Int.natAbs_mul,Nat.mul_assoc (x.2.natAbs*y.2.natAbs)]
  exact Nat.mul_le_mul_left _ (single h k x.1 y.1 hp)

#print axioms shifted
#print axioms mismatch
#print axioms single
#print axioms aggregate
end BucketTail
