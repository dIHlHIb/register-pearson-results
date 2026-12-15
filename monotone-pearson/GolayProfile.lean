import GolayScales
namespace TripleSearch

namespace Trains

def small : List Scale := [⟨1,2376,51⟩,⟨2,276,19⟩,⟨4,32,6⟩,⟨8,3,2⟩,⟨16,1,2⟩]
def profile : List Scale := [
  ⟨1,159181887423243091968,6442411613905⟩,
  ⟨2,18497581657214681088,2367389801319⟩,
  ⟨4,2149494095741976576,797316439536⟩,
  ⟨8,249779941683757056,263613007183⟩,
  ⟨16,29025443424632832,86770252893⟩,
  ⟨32,3372874380214272,28529640592⟩,
  ⟨64,391941698125824,9377830188⟩,
  ⟨128,45545216753664,3082326228⟩,
  ⟨256,5292539117568,1013088496⟩,
  ⟨512,615014535168,332977050⟩,
  ⟨1024,71467186176,109441177⟩,
  ⟨2048,8304777216,35970551⟩,
  ⟨4096,965048832,11822611⟩,
  ⟨8192,112142592,3885793⟩,
  ⟨16384,13031424,1277162⟩,
  ⟨32768,1514304,419771⟩,
  ⟨65536,175968,137968⟩,
  ⟨131072,20448,45346⟩,
  ⟨262144,2376,14903⟩,
  ⟨524288,276,4897⟩,
  ⟨1048576,32,1606⟩,
  ⟨2097152,3,426⟩,
  ⟨4194304,1,401⟩]
def denom : Int := 497388933967824200959420376729049088149202952662568264247910098262396528524654314367795490474725399575126024575420266115771395361531028070104640690433200
def width : Nat := 4194304
def cells : Nat := 10000000000002
def groups : Nat := 316

def coeff (z : Int) (r : Scale) := z*r.w / r.m
def size : List Scale → Nat
  | [] => 0
  | r::rs => r.m+size rs

def exact (z : Int) (r : Scale) : Bool :=
  decide (coeff z r*r.m=z*r.w)

def e3 (z : Int) : List Scale → Int
  | [] => 0
  | r::rs =>
    let h : Int := r.h
    (r.m:Int)*coeff z r*coeff z r*(2*h)*(4*h*h-1)+e3 z rs

def bounded (H : Nat) (r : Scale) := decide (r.h≤H)

theorem support (rs : List Scale) (H d : Nat)
    (ok : rs.all (bounded H)=true) (hd : 2*H≤d) : signal rs d=0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.all_cons,Bool.and_eq_true,bounded,decide_eq_true_eq] at ok
    have e : response r.h d=0 := by
      rw [distant r.h d (by omega)]
      split
      · rw [show d=2*r.h by omega,show (↑(2*r.h):Int)=(r.h:Int)+r.h by omega]
        simp only [Int.mul_add,Int.add_mul];omega
      rfl
    rw [signal,ih ok.2,e,Int.mul_zero,Int.add_zero]

/-- The quotient is 3 (z*signal(0))² / (8 size e3).
Here e3 is three times the ramp energy before making four copies. -/
def verifies (rs : List Scale) (H : Nat) (z a b : Int) :=
  valid 1 rs && rs.all (bounded H) && rs.all (exact z) &&
    decide (0<z ∧ 0<signal rs 0 ∧ 0<e3 z rs ∧
    8*a*size rs*e3 z rs < 3*b*(z*signal rs 0)*(z*signal rs 0))

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

theorem compactCheck : verifies small 16 1938 36045 100000=true := by decide +kernel

theorem profileCheck :
    size profile=cells ∧ verifies profile width denom 3622689366 10000000000=true :=
  by decide +kernel

theorem side (d : Nat) (hd : 0<d) : signal profile d≤0 ∧
    (8388608≤d → signal profile d=0) := by
  have u := profileCheck.2
  simp only [verifies,Bool.and_eq_true] at u
  exact ⟨negative 1 d _ u.1.1.1 hd,fun h => support _ width d u.1.1.2 h⟩

#print axioms support
#print axioms compactCheck
#print axioms profileCheck
#print axioms side
end Trains
end TripleSearch
