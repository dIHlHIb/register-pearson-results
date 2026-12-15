import TraceScale
namespace TripleSearch.Trace
open BlockError Coherent CorrelationKernel

open PatternBound

def amplitude (y : Seq) (n : Nat) := mag (y 0)+mag (y n)
def area (y : Seq) (n : Nat) := total n (fun i => mag (y i))

theorem sumSquares (y : Seq) (n : Nat) (a d : Int)
    (aff : ∀ i, i<n → y i=a+i*d) :
    total n (sq y)=RampEnergy.mass a d n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total,ih (fun i hi => aff i (by omega)),sq,aff n (by omega)]
    rfl

theorem endpoints (N a b d w e : Int) (pos : 1≤N)
    (mul : w=N*d) (last : b=a+w-d)
    (law : 12*e=3*(N*((a+b)*(a+b)))+N*(w*w)-w*d) :
    N*((mag a+mag b)*(mag a+mag b))≤12*e := by
  have v := Int.mul_nonneg (show 0≤N by omega) (RampEnergy.sqn (a+b))
  have z := Int.mul_nonneg (show 0≤N-1 by omega)
    (Int.mul_nonneg (show 0≤N by omega) (RampEnergy.sqn d))
  have link : N*((b-a)*(b-a))+2*((N-1)*(N*(d*d)))=N*(w*w)-w*d := by
    rw [show b-a=w-d by omega,Int.sub_mul,Int.mul_sub,Int.mul_sub,Int.mul_sub,Int.sub_mul,
      Int.one_mul]
    simp only [mul,Int.mul_sub,Int.mul_assoc,Int.mul_left_comm d N]
    omega
  have u := Int.mul_nonneg (show 0≤N by omega) (RampEnergy.sqn (b-a))
  have h : mag a+mag b=a+b ∨ mag a+mag b= -(a+b) ∨
      mag a+mag b=b-a ∨ mag a+mag b= -(b-a) := by
    unfold mag;split <;> split <;> omega
  rcases h with h|h|h|h <;> rw [h] <;> (try simp only [Int.neg_mul_neg]) <;> omega

theorem amplitudeCost (y : Seq) (n : Nat) (a d : Int)
    (aff : ∀ i, i<n+1 → y i=a+i*d) :
    ((n+1:Nat):Int)*(amplitude y n*amplitude y n)≤12*total (n+1) (sq y) := by
  rw [sumSquares y _ a d aff,amplitude,aff 0 (by omega)]
  simp only [Int.natCast_zero, Int.zero_mul,Int.add_zero]
  let N : Int := (n+1:Nat)
  have b : y n=a+N*d-d := by
    rw [aff _ (by omega)]
    unfold N
    rw [Int.natCast_succ,Int.add_mul,Int.one_mul];omega
  exact endpoints N a (y n) d (N*d) _ (by unfold N;omega) rfl b
    (RampEnergy.main a d (n+1) N (N*d) (a+y n) rfl rfl (by omega))

theorem areaCost (y : Seq) (n : Nat) : area y n*area y n≤(n:Int)*total n (sq y) := by
  have eq : sq (fun i => mag (y i))=sq y := by
    funext i
    simp only [sq,mag]
    split <;> first | rfl | exact Int.neg_mul_neg _ _
  have h := cauchy n (fun i => mag (y i))
  rw [eq] at h
  exact h

theorem mixedCost (y : Seq) (n : Nat) (a d : Int)
    (aff : ∀ i, i<n+1 → y i=a+i*d) :
    amplitude y n*area y (n+1)≤4*total (n+1) (sq y) := by
  let N : Int := (n+1:Nat)
  let U := amplitude y n
  let V := area y (n+1)
  let E := total (n+1) (sq y)
  have h : N*(U*U)≤12*E := amplitudeCost y n a d aff
  have t : V*V≤N*E := areaCost y (n+1)
  have z : 0≤E := energyPos _ _
  apply squareBound (by omega)
  apply Int.le_of_mul_le_mul_left _ (show 0<N by unfold N; omega)
  change N*(U*V*(U*V))≤N*(4*E*(4*E))
  have g := Int.mul_le_mul h t (RampEnergy.sqn V)
    (by omega)
  rw [show N*(U*U)*(V*V)=N*(U*V*(U*V)) by ac_rfl,
      show 12*E*(N*E)=12*(N*(E*E)) by ac_rfl] at g
  have := Int.mul_nonneg (show 0≤N by unfold N;omega) (RampEnergy.sqn E)
  rw [show N*(4*E*(4*E))=4*4*(N*(E*E)) by ac_rfl]
  omega

#print axioms sumSquares
#print axioms endpoints
#print axioms amplitudeCost
#print axioms areaCost
#print axioms mixedCost
end TripleSearch.Trace
