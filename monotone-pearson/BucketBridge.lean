import BucketTail
import BucketMoment

/-! Certified moment answers on a whole coarse bucket or any subinterval
    addressed by exact prefix moments. The unsigned convolution only
    enters the coarse estimate. -/
namespace BucketBridge
open BucketMoment
open BucketTail (weighted val fee poly)

def coarseMass (h k : Nat) (xs ys : List Event) :=
  let c := conv (massRow h xs) (massRow h ys)
  (c (k/h)).toNat + if k/h=0 then 0 else (c (k/h-1)).toNat

private theorem addMass (l : List Event) (f g : Event → Nat) :
    (l.map (fun x => f x+g x)).sum=(l.map f).sum+(l.map g).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons,List.sum_cons,ih]; omega

private theorem diagZero (d w z : Nat) (hz : z=0) :
    (if d=z then w else 0)=w*(if d≤z ∧ z≤d+1 then 1 else 0) := by
  split <;> split <;> omega

private theorem diagNonzero (d w z : Nat) (hz : z≠0) :
    (if d=z then w else 0)+(if d=z-1 then w else 0)=w*(if d≤z ∧ z≤d+1 then 1 else 0) := by
  split <;> split <;> split <;> omega

theorem coarseExact (h k : Nat) (xs ys : List Event) :
    coarseMass h k xs ys=BucketTail.mass h k xs ys := by
  simp only [coarseMass,eleventh,show ∀ n : Nat, (n:Int).toNat=n from fun _ => rfl]
  unfold diag BucketTail.mass
  split
  · rename_i z
    rw [Nat.add_zero]
    apply congrArg List.sum
    apply List.map_congr_left
    intro x _
    apply congrArg List.sum
    apply List.map_congr_left
    intro y _
    exact diagZero _ _ _ z
  · rename_i nz
    rw [←addMass]
    apply congrArg List.sum
    apply List.map_congr_left
    intro x _
    rw [←addMass]
    apply congrArg List.sum
    apply List.map_congr_left
    intro y _
    exact diagNonzero _ _ _ nz

private theorem polynomial (k : Int) : cubic k=poly k := by
  simp only [cubic,poly,Int.pow_succ,Int.pow_zero,Int.one_mul]

/-- Ten earlier-bucket products give the estimate, and the two adjacent
    coefficients of the unsigned product pay for its error. -/
theorem coarse (h k : Nat) (xs ys : List Event) (hp : 0<h) :
    (weighted (val k) xs ys-readout h (k/h) xs ys k).natAbs≤
      coarseMass h k xs ys*(h*(h-1)*(h-2)) := by
  rw [coarseExact]
  have eq : readout h (k/h) xs ys k=weighted (BucketTail.approx h k) xs ys := by
    rw [←earlier]
    unfold weighted
    apply congrArg List.sum
    apply List.map_congr_left
    intro x _
    apply congrArg List.sum
    apply List.map_congr_left
    intro y _
    unfold BucketTail.approx
    rw [polynomial]
    split <;> simp
  rw [eq]
  exact BucketTail.aggregate _ _ _ _ hp

def rangeMass (a : Nat) (xs ys : List Event) :=
  (xs.map (fun x => (ys.map (fun y =>
    if x.1+y.1<a then x.2.natAbs*y.2.natAbs else 0)).sum)).sum

def subMass (a h : Nat) (xs ys : List Event) :=
  (xs.map (fun x => (ys.map (fun y =>
    if a≤x.1+y.1 ∧ x.1+y.1<a+h then x.2.natAbs*y.2.natAbs else 0)).sum)).sum

theorem subExact (a h : Nat) (xs ys : List Event) :
    rangeMass a xs ys+subMass a h xs ys=rangeMass (a+h) xs ys := by
  unfold rangeMass subMass
  rw [←addMass]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  rw [←addMass]
  apply congrArg List.sum
  apply List.map_congr_left
  intro y _
  split <;> split <;> split <;> omega

def headTerm (a k i j : Nat) :=
  if i+j<a then poly ((k:Int)-i-j) else 0

theorem headExact (a k : Nat) (xs ys : List Event) :
    readout 1 a xs ys k=weighted (headTerm a k) xs ys := by
  rw [←bucketSum]
  unfold terms weighted
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  apply congrArg List.sum
  apply List.map_congr_left
  intro y _
  unfold headTerm
  simp only [Nat.div_one,polynomial]
  split <;> simp

private theorem boundSum (xs : List Event) (f g : Event → Int) (w : Event → Nat) (B : Nat)
    (each : ∀ x, (f x-g x).natAbs≤w x*B) :
    ((xs.map f).sum-(xs.map g).sum).natAbs≤(xs.map w).sum*B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,Nat.add_mul]
    rw [show f x+(xs.map f).sum-(g x+(xs.map g).sum)=
      (f x-g x)+((xs.map f).sum-(xs.map g).sum) by omega]
    exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add (each x) ih)

/-- On a refined interval only events whose exact index falls into the
    interval can contribute to the radius. Both endpoints are prefix queries. -/
theorem fine (a h k : Nat) (xs ys : List Event) (lo : a≤k) (hi : k<a+h) :
    (weighted (val k) xs ys-readout 1 a xs ys k).natAbs≤
      (rangeMass (a+h) xs ys-rangeMass a xs ys)*(h*(h-1)*(h-2)) := by
  rw [←subExact,Nat.add_sub_cancel_left,headExact]
  unfold weighted subMass
  apply boundSum
  intro x
  apply boundSum
  intro y
  rw [←Int.mul_sub,Int.natAbs_mul,Int.natAbs_mul]
  unfold val headTerm
  by_cases early : x.1+y.1<a
  · rw [if_pos (show x.1+y.1≤k by omega),if_pos early,Int.sub_self]
    simp
  rw [if_neg early]
  by_cases future : k<x.1+y.1
  · rw [if_neg (by omega : ¬ x.1+y.1≤k),Int.sub_self]; simp
  rw [if_pos (show x.1+y.1≤k by omega),if_pos (show a≤x.1+y.1 ∧ x.1+y.1<a+h by omega),
    Int.sub_zero]
  exact Nat.mul_le_mul_left _ (BucketTail.polyBound _ _ (by omega))

/-- For sorted ys these are lookups in prefix tables at the lower
    bound of the cutoff. No array indexed by the signal length is needed. -/
def beforeMoment (ys : List Event) (p cut : Nat) :=
  (ys.map (fun y => if y.1<cut then y.2*(y.1:Int)^p else 0)).sum

def beforeMass (ys : List Event) (cut : Nat) :=
  (ys.map (fun y => if y.1<cut then y.2.natAbs else 0)).sum

def fastChannel (a : Nat) (xs ys : List Event) (p q : Nat) :=
  (xs.map (fun x => (x.2*(x.1:Int)^p)*beforeMoment ys q (a-x.1))).sum

def fastMass (a : Nat) (xs ys : List Event) :=
  (xs.map (fun x => x.2.natAbs*beforeMass ys (a-x.1))).sum

private theorem spread (ys : List Event) (z : Int) (f : Event → Int) :
    z*(ys.map f).sum=(ys.map (fun y => z*f y)).sum := by
  induction ys with
  | nil => simp
  | cons y ys ih => simp only [List.map_cons,List.sum_cons,Int.mul_add,ih]

private theorem spreadNat (ys : List Event) (z : Nat) (f : Event → Nat) :
    z*(ys.map f).sum=(ys.map (fun y => z*f y)).sum := by
  induction ys with
  | nil => simp
  | cons y ys ih => simp only [List.map_cons,List.sum_cons,Nat.mul_add,ih]

theorem channelFast (a : Nat) (xs ys : List Event) (p q : Nat) :
    channel 1 a xs ys p q=fastChannel a xs ys p q := by
  rw [←monomial]
  unfold terms fastChannel beforeMoment
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  rw [spread]
  apply congrArg List.sum
  apply List.map_congr_left
  intro y _
  simp only [Nat.div_one,show y.1<a-x.1 ↔ x.1+y.1<a by omega]
  split
  · ac_rfl
  · rw [Int.mul_zero]

theorem massFast (a : Nat) (xs ys : List Event) :
    rangeMass a xs ys=fastMass a xs ys := by
  unfold rangeMass fastMass beforeMass
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  rw [spreadNat]
  apply congrArg List.sum
  apply List.map_congr_left
  intro y _
  simp only [show y.1<a-x.1 ↔ x.1+y.1<a by omega]
  split <;> simp

def fastReadout (a k : Nat) (xs ys : List Event) :=
  let c := fastChannel a xs ys
  evaluate k (c 0 0) (c 1 0+c 0 1) (c 2 0+2*c 1 1+c 0 2)
    (c 3 0+3*c 2 1+3*c 1 2+c 0 3)

theorem fineFast (a h k : Nat) (xs ys : List Event) (lo : a≤k) (hi : k<a+h) :
    (weighted (val k) xs ys-fastReadout a k xs ys).natAbs≤
      (fastMass (a+h) xs ys-fastMass a xs ys)*(h*(h-1)*(h-2)) := by
  simpa only [fastReadout,readout,channelFast,massFast] using fine a h k xs ys lo hi

#print axioms channelFast
#print axioms massFast
#print axioms fineFast
#print axioms coarseExact
#print axioms coarse
#print axioms subExact
#print axioms headExact
#print axioms fine
end BucketBridge
