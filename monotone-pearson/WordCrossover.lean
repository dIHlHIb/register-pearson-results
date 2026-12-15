import WordTail
namespace TripleSearch

/-- Degree-two equality certificate for the two active cycle energies
at text/template budget ratio 3/2. U,V,T scale 1,p,p². -/
def crossEq (p q : Int) := 164*(p*p)+534*(p*q)-177*(q*q)

theorem rootWindow :
    crossEq 30322311 100000000<0 ∧ 0<crossEq 30322312 100000000 := by decide

def shortJoint (u v t : Int) := 21*(38*u-32*v+7*t)
def longJoint (u v t : Int) := 621*u-138*v+311*t

theorem jointMeeting (u v t : Int) (h : 164*t+534*v-177*u=0) :
    shortJoint u v t = longJoint u v t := by
  unfold shortJoint longJoint
  omega

theorem slopes (u v : Int) (p : 0<u) (a : 30322311*u≤100000000*v)
    (b : 100000000*v≤30322312*u) :
    21*(-32*u+14*v)<0 ∧ 0< -138*u+622*v := by omega

/-- If both energies have common value at p, cancellation of the linear
terms leaves a nonnegative multiple of (x-p)² for every comparison x. -/
theorem mixMinimum (b c w d : Int) (n : b<0) (p : 0<c) :
    0 ≤ c*(b*d+147*w*w)+(-b)*(c*d+311*w*w) := by
  have a := Int.mul_nonneg (Int.le_of_lt p) (RampEnergy.sqn w)
  have f := Int.mul_nonneg (show 0≤ -b by omega) (RampEnergy.sqn w)
  simp only [Int.mul_add,Int.mul_assoc,Int.neg_mul,Int.mul_left_comm c b,
    Int.mul_left_comm c 147,Int.mul_left_comm b 311] at f ⊢
  omega

#print axioms rootWindow
#print axioms jointMeeting
#print axioms slopes
#print axioms mixMinimum
/-- The neighboring cycles have charges 4/3 and 5/3. Energy units
are 1260 times the cost per template piece. -/
theorem neighborCycles (u v t : Int) (h : 164*t+534*v-177*u=0) :
    28*(72*u-48*v+38*t)+6*(344*u-92*v+79*t)=6*longJoint u v t := by
  unfold longJoint; omega

theorem adjacentSlopes (u v : Int) (p : 0<u) (b : 100000000*v≤30322312*u) :
    76*v-48*u<0 ∧ 158*v-92*u<0 := by omega

#print axioms neighborCycles
#print axioms adjacentSlopes
end TripleSearch
