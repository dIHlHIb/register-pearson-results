import BinaryYoung
namespace BinaryPearson
open Coherent CorrelationKernel MarginRaw BlockError Carrier PieceSigns PatternBound PatternBound.Bounded
variable {r s W g J a m q i j n k P L d T b : Nat} {U A B : Int} {x y : Seq}


def dir (s : Nat → Bool) (i : Nat) := one (s (i+1))-one (s i)
def score (s : Nat → Bool) (n : Nat) (z : Seq) :=
  total n (fun i => dir s i*z i)

theorem squares (s : Nat → Bool) (n : Nat) :
    total n (sq (dir s))=(switches n s:Int) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [switches,total,ih,Int.natCast_add,sq,dir]
    cases h : s n <;> cases g : s (n+1) <;> simp [one,jump,h,g]

theorem dotCost (x y : Seq) (n : Nat) :
    let v := total n (fun i => x i*y i)
    v*v≤total n (sq x)*total n (sq y) := by
  intro v
  have h (i j : Nat) : 2*(x i*y i*(x j*y j)) ≤
      sq x i*sq y j+sq x j*sq y i := by
    have t := RampEnergy.sqn (x i*y j-x j*y i)
    rw [Int.sub_mul,Int.mul_sub,Int.mul_sub] at t
    unfold sq
    rw [show x i*y j*(x i*y j)=x i*x i*(y j*y j) by ac_rfl,
        show x j*y i*(x j*y i)=x j*x j*(y i*y i) by ac_rfl,
        show x i*y j*(x j*y i)=x i*y i*(x j*y j) by ac_rfl,
        show x j*y i*(x i*y j)=x i*y i*(x j*y j) by ac_rfl] at t
    omega
  have p (i) : 2*(x i*y i*v)≤sq x i*total n (sq y)+total n (sq x)*sq y i := by
    have t := mono n (fun j => 2*(x i*y i*(x j*y j)))
      (fun j => sq x i*sq y j+sq x j*sq y i) (fun j _ => h i j)
    rwa [left,left,Carrier.add,left,factor] at t
  have v' := mono n (fun i => 2*(x i*y i*v))
    (fun i => sq x i*total n (sq y)+total n (sq x)*sq y i) (fun i _ => p i)
  rw [left,factor,Carrier.add,factor,left] at v'
  unfold v at *
  omega

theorem deriv (W : Nat) (x y : Seq) :
    forward (prodAt W x y)=prodAt W (forward x) y := by
  funext i
  rw [forward,←PatternBound.dot,←PatternBound.dot,←PatternBound.dot]
  simp only [forward,Int.mul_sub,Carrier.sub,show ∀ j, i+j+1=i+1+j from fun j => by omega]

theorem signedEnergy (s : Nat → Bool) (n W : Nat) (x y : Seq) :
    let v := score s (n+1) (forward (prodAt W x y))
    let f := Bounded.mass (n+W) (forward x)
    v*v≤(switches (n+1) s:Int)*(f*f*((W:Int)*cov W y y)) := by
  rw [deriv]
  have h := dotCost (dir s) (prodAt W (forward x) y) (n+1)
  dsimp only at h
  rw [squares] at h
  exact Int.le_trans h (Int.mul_le_mul_of_nonneg_left (reverseYoung n W (forward x) y) (by omega))
#print axioms signedEnergy


theorem abel (s : Nat → Bool) (n : Nat) (v : Seq) :
    score s (n+1) v≤mag (v 0)+2*Bounded.mass n (forward v) := by
  have e : score s (n+1) v+one (s 0)*v 0-one (s (n+1))*v n≤Bounded.mass n (forward v) := by
    induction n with
    | zero =>
      simp only [score,total,dir,Int.sub_mul,Bounded.mass]; omega
    | succ n ih =>
      unfold score Bounded.mass at *
      rw [total,total.eq_2 (fun i => mag (forward v i))]
      rw [dir,Int.sub_mul,forward]
      have pos : 0≤mag (v (n+1)-v n) := nn _
      have le : v n-v (n+1)≤mag (v (n+1)-v n) := by unfold mag; split <;> omega
      by_cases t : s (n+1)=true
      · rw [show one (s (n+1))=1 by simp [one,t],Int.one_mul] at ih ⊢
        omega
      rw [show one (s (n+1))=0 by simp [one,t],Int.zero_mul] at ih ⊢
      omega
  have t : (one (s (n+1))-one (s 0))*v 0≤mag (v 0) := by
    unfold one mag; (repeat' split) <;> simp <;> omega
  have u : one (s (n+1))*(v n-v 0)≤Bounded.mass n (forward v) := by
    have l : v n-v 0≤Bounded.mass n (forward v) := by
      clear e t
      induction n with
      | zero => simp [Bounded.mass,total]
      | succ n ih =>
        unfold Bounded.mass at *
        rw [total,forward]
        have h : v (n+1)-v n≤mag (v (n+1)-v n) := by unfold mag; split <;> omega
        omega
    have z : 0≤Bounded.mass n (forward v) := nonneg _ _ (fun _ _ => nn _)
    unfold one; split <;> simp only [Int.one_mul,Int.zero_mul] <;> omega
  rw [Int.mul_sub] at u
  rw [Int.sub_mul] at t
  omega

theorem signedVariation (s : Nat → Bool) (n W : Nat) (x y : Seq) (k : Nat)
    (parts : Parts y W k) (wp : 0<W) :
    let v := score s (n+1) (forward (prodAt W x y))
    let f := Bounded.mass (n+W) (forward x)
    v*v≤(2+128*(k:Int))*(f*f*((W:Int)*cov W y y)) := by
  rw [deriv]
  let u := prodAt W (forward x) y
  let f := Bounded.mass (n+W) (forward x)
  have b : mag (score s (n+1) u)≤mag (u 0)+2*(tv W y*f) := by
    have a := abel s n u
    have c := abel (fun j => !(s j)) n u
    have h : score (fun j => !(s j)) (n+1) u=(-1)*score s (n+1) u := by
      unfold score
      rw [←left]
      apply congrSum
      intro i _
      unfold dir
      cases e : s i <;> cases z : s (i+1) <;> simp [one,e,z]
    rw [h,Int.neg_mul,Int.one_mul] at c
    have z : Bounded.mass n (forward u)≤tv W y*f := byTemplate _ _ _ _
    unfold mag at *; (repeat' split) <;> omega
  have l := Int.mul_self_le_mul_self (nn _) b
  have p (v : Int) : mag v*mag v=v*v := by unfold mag; split <;> first | exact Int.neg_mul_neg _ _ | rfl
  rw [p] at l
  have z := dif (mag (u 0)) (-(2*(tv W y*f)))
  rw [Int.sub_neg,Int.neg_mul_neg,p,show 2*(tv W y*f)*(2*(tv W y*f))=
    4*((tv W y*tv W y)*(f*f)) by rw [show (4:Int)=2*2 by decide]; ac_rfl] at z
  have e : u 0*u 0≤f*f*((W:Int)*cov W y y) := by
    have a := portion (W:=n+1) (i:=0) (n:=1) u (by omega)
    simp only [total,sq,shift,Nat.zero_add,Int.zero_add] at a
    exact Int.le_trans a (reverseYoung n W _ _)
  have t := Int.mul_le_mul_of_nonneg_right (parts.bound wp) (RampEnergy.sqn f)
  rw [show 16*(k:Int)*((W:Int)*cov W y y)*(f*f)=16*(k*(f*f*((W:Int)*cov W y y))) by ac_rfl] at t
  change score s (n+1) u*score s (n+1) u≤(2+128*(k:Int))*(f*f*((W:Int)*cov W y y))
  rw [Int.add_mul,Int.mul_assoc 128]; omega
#print axioms signedVariation

end BinaryPearson
