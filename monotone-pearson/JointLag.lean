import JointSquare
namespace TripleSearch.Joint
open BlockError Coherent CorrelationKernel MarginRaw PatternBound Trace

structure Sample where
  t : Nat
  h : Nat
  w : Int

def Allowed (D : Int) (p : Sample) :=
  0<p.h ∧ 0≤p.w ∧ p.w*p.w*p.h≤D*D ∧
  p.w*p.w*(16*p.h*p.h*p.h) ≤ D*D*(9*((p.h:Int)*p.h)-1)

def Far (b : Int) (a c : Sample) :=
  b*b*(a.w*a.h)≤c.w*c.h ∧ b*b*c.w≤a.w

def delta (x y : Seq) (n : Nat) (p : Sample) :=
  product x y n (p.t+p.h)-product x y n p.t

def bandAt (x y : Seq) (n : Nat) (p : Sample) : Band :=
  ⟨p.w*mag (delta x y (n+1) p),p.w*p.h*amplitude y n,p.w*area y (n+1)⟩

theorem headBound (x y : Seq) (bin : binary x) (n : Nat) (ap : Ledger.AP y n 1)
    (p : Sample) {D : Int} (ok : Allowed D p) :
    let v := p.w*mag (delta x y n p)
    v*v≤D*D*total n (sq y) := by
  intro v
  have h := Lag.upper ap x bin p.h p.t ok.1
  rw [Int.natCast_one,Int.one_mul] at h
  let den := 9*((p.h:Int)*p.h)-1
  let num := 16*(p.h:Int)*p.h*p.h
  let e := total n (sq y)
  let g := delta x y n p
  have pos : 0<den := (Lag.positive (p.h:Int) (by have := ok.1;omega)).1
  have t : den*(g*g)≤num*e := h
  have u := Int.mul_le_mul_of_nonneg_left t (RampEnergy.sqn p.w)
  have a := Int.mul_le_mul_of_nonneg_right ok.2.2.2 (energyPos n y)
  apply Int.le_of_mul_le_mul_left _ pos
  change den*(p.w*mag g*(p.w*mag g))≤den*(D*D*e)
  rw [show p.w*mag g*(p.w*mag g)=p.w*p.w*(mag g*mag g) by ac_rfl,
    Lag.sqmag,Int.mul_left_comm den]
  apply Int.le_trans u
  rw [←Int.mul_assoc,show den*(D*D*e)=D*D*den*e by ac_rfl]
  exact a

theorem mixed (U V w h D e : Int) (hp : 0≤h) (ep : 0≤e)
    (wage : w*w*h≤D*D) (both : U*V≤4*e) :
    w*h*U*(w*V)≤4*(D*D*e) := by
  rw [show w*h*U*(w*V)=w*w*h*(U*V) by ac_rfl]
  have t := Int.mul_le_mul_of_nonneg_left both (Int.mul_nonneg (RampEnergy.sqn w) hp)
  apply Int.le_trans t
  rw [Int.mul_left_comm _ 4]
  have := Int.mul_le_mul_of_nonneg_right wage ep
  omega

#print axioms headBound
#print axioms mixed
end TripleSearch.Joint
