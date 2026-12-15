import BitEnvelope
import BitConcentration
namespace PatternBound.Bounded
open Coherent CorrelationKernel MarginRaw BlockError Carrier PieceSigns
variable {V F L a b c d p q G : Int} {W n i j k : Nat} {x y : Seq}


/-- Squared numerator-charge test at one dyadic scale. -/
def Pays (W i : Nat) (Y G v : Int) :=
  (W:Int)*Y*(2^i*2^i)≤4*(G*G)*(v*v)

theorem crossPay {u v Y : Int} (hi : Pays W i Y G u) (hj : Pays W j Y G v)
    (a : 0≤u) (b : 0≤v) :
    (W:Int)*Y*(2^i*2^j)≤4*(G*G)*(u*v) := by
  have ng := Int.mul_nonneg (show (0:Int)≤4 by decide) (RampEnergy.sqn G)
  have m := Int.mul_nonneg ng (Int.mul_nonneg a b)
  by_cases y : Y<0
  · apply Int.le_trans _ m
    have t := Int.mul_nonpos_of_nonpos_of_nonneg
      (Int.mul_nonpos_of_nonneg_of_nonpos (show 0≤(W:Int) by omega) (Int.le_of_lt y))
      (Int.mul_nonneg (show 0≤(2:Int)^i from Int.le_of_lt (Int.pow_pos (by decide)))
        (show 0≤(2:Int)^j from Int.le_of_lt (Int.pow_pos (by decide))))
    exact t
  unfold Pays at hi hj
  have l := Int.mul_le_mul hi hj
    (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (RampEnergy.sqn _))
    (Int.mul_nonneg ng (RampEnergy.sqn u))
  let C := (W:Int)*Y*(2^i*2^j)
  let T := 4*(G*G)*(u*v)
  have s : C*C≤T*T := by
    unfold C T
    have aux (x y : Int) (e : x=y) : x≤y := by omega
    exact Int.le_trans (aux _ _ (by ac_rfl)) (Int.le_trans l (aux _ _ (by ac_rfl)))
  change C≤T
  change 0≤T at m
  by_cases t : C≤T
  · exact t
  have p := Int.mul_self_le_mul_self (show 0≤T+1 by omega) (show T+1≤C by omega)
  rw [Int.add_mul,Int.mul_add,Int.mul_one,Int.one_mul] at p
  omega

def one (d : Bool) : Int := if d then 1 else 0

theorem sumPay {r t : Nat} {Y : Int} {f h : Nat → Bool} {u v : Seq}
    (au : ∀ k, k<r → f k=true → Pays W i Y G (u k))
    (av : ∀ k, k<t → h k=true → Pays W j Y G (v k)) :
    (W:Int)*Y*(2^i*2^j)*(total r (fun k => one (f k))*total t (fun k => one (h k)))≤
    4*(G*G)*(mass r u*mass t v) := by
  let C := (W:Int)*Y*(2^i*2^j)
  let R := 4*(G*G)
  have pos : 0≤R := Int.mul_nonneg (by decide) (RampEnergy.sqn _)
  have bound (k) (b : k<r) (l) (c : l<t) :
      C*(one (f k)*one (h l))≤R*(mag (u k)*mag (v l)) := by
    have nn := Int.mul_nonneg pos (Int.mul_nonneg (nn (u k)) (nn (v l)))
    by_cases p : f k=true
    · by_cases q : h l=true
      · have pu := au k b p
        have pv := av l c q
        have a (x : Int) : mag x*mag x=x*x := by
          rw [←magMul]; unfold mag; split
          · have := RampEnergy.sqn x; omega
          rfl
        rw [show one (f k)=1 by simp [one,p],show one (h l)=1 by simp [one,q],Int.one_mul,Int.mul_one]
        exact crossPay (by unfold Pays; rw [a]; exact pu) (by unfold Pays; rw [a]; exact pv)
          (PatternBound.nn _) (PatternBound.nn _)
      simpa only [one,if_neg q,Int.mul_zero]
    simpa only [one,if_neg p,Int.zero_mul,Int.mul_zero]
  change C*(_*_)≤R*(_*_)
  unfold mass
  rw [←factor,←factor r (fun k => mag (u k)),←left,←left r _ R]
  apply mono
  intro k b
  dsimp only
  rw [←left,←left t _ (mag (u k)),←left,←left t _ R]
  exact mono _ _ _ (bound k b)
#print axioms sumPay


/-- The slices X i can be different overlapping hulls in the text.
Positions charged to a level are a subset of the edges of its hull. -/
structure Slices (W n r s a b : Nat) (G : Int) (y : Seq) (f : Nat → Nat) where
  X : Nat → Seq
  width : Nat → Nat
  mark : Nat → Nat → Bool
  wp : 0<W
  yp : 0<cov W y y
  template : tv W y≤(W:Int)*(8*s*2^b)
  short : ∀ i, i<n → width i+width i≤W
  leftEnd : ∀ i, i<n → varAt W (X i) 0≤4*(W*(2:Int)^i*2^i)
  rightEnd : ∀ i, i<n → varAt W (X i) (width i)≤4*(W*(2:Int)^i*2^i)
  text : ∀ i, i<n → mass (width i+W-1) (forward (X i))≤4*r*2^a
  paid : ∀ i, i<n → ∀ k, k<width i → mark i k=true →
    Pays W i (cov W y y) G (forward (prodAt W (X i) y) k)
  count : ∀ i, i<n → (f i:Int)=total (width i) (fun k => one (mark i k))

variable {f : Nat → Nat} {a b r s g : Nat}

theorem Slices.decay (h : Slices W n r s a b g y f) :
    ScaleWindow.Decay f n (a+b) (22528*r*s*(g*g)) := by
  intro i j le hj
  have hi : i<n := by omega
  have L := crossScale (h.X i) (h.X j) y h.wp (h.short i hi)
    (h.leftEnd i hi) (h.rightEnd i hi) h.yp h.template (h.text j hj)
    (sumPay (h.paid i hi) (h.paid j hj))
  rw [←h.count _ hi,←h.count _ hj] at L
  apply Int.ofNat_le.mp
  rw [Nat.pow_add 2 i,Nat.pow_add 2 a]
  simp only [Int.natCast_mul,Int.natCast_pow,show ((2:Nat):Int)=2 by decide,
    show ((22528:Nat):Int)=22528 by decide]
  refine Int.le_trans L ?_
  rw [show (22528:Int)=704*4*8 by decide]
  have aux (x y : Int) (e : x=y) : x≤y := by omega
  exact aux _ _ (by ac_rfl)

theorem Slices.localize (h : Slices W n r s a b g y f) :
    let K := VariationBudget.total f n
    K*K≤720896*r*s*(g*g) ∨ ∃ i j, i+j≤n ∧ j≤a+b+1 ∧
      K≤2*VariationBudget.total (fun k => f (i+k)) j := by
  rw [show 720896=32*22528 by decide]
  simp only [Nat.mul_assoc]
  simpa only [Nat.mul_assoc] using ScaleWindow.concentrate h.decay

#print axioms Slices.localize

end PatternBound.Bounded
