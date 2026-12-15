import SharpMoment
namespace TripleSearch.Lag
open BlockError Coherent CorrelationKernel MarginRaw PatternBound Trace

def ap (a s : Int) : Seq := fun i => a+(i:Int)*s
def tail (x : Seq) (n v : Nat) := total v (shift x (n-v))

theorem progression (a s : Int) (u : Nat) :
    2*total u (ap a s)=(u:Int)*(2*a+((u:Int)-1)*s) := by
  induction u with
  | zero => simp [total]
  | succ u ih =>
    rw [total,Int.mul_add,ih,ap]
    simp only [Int.natCast_succ,Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,Int.one_mul]
    omega

theorem pairSum (a s : Int) (n u v : Nat) (ok : v≤n) :
    2*(tail (ap a s) n v-total u (ap a s))=
      (2*a+((n:Int)-1)*s)*((v:Int)-u)+
      s*((u:Int)*(n-u)+(v:Int)*(n-v)) := by
  have e : shift (ap a s) (n-v)=ap (a+((n:Int)-v)*s) s := by
    funext i; simp only [shift,ap,Int.natCast_add,Int.ofNat_sub ok,Int.add_mul,Int.add_assoc]
  rw [tail,e,Int.mul_sub,progression,progression]
  simp only [Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,Int.one_mul,Int.mul_assoc,
    Int.mul_left_comm (v:Int) 2,Int.mul_left_comm (u:Int) 2,Int.mul_left_comm s (u:Int),
    Int.mul_left_comm s (v:Int),Int.mul_left_comm (v:Int) (n:Int),Int.mul_left_comm (u:Int) (n:Int),
    Int.mul_left_comm s (n:Int),Int.mul_comm s (v:Int),
    Int.mul_comm s (u:Int),Int.mul_comm s (n:Int),Int.mul_comm (u:Int) a,Int.mul_comm (v:Int) a]
  omega

theorem squares (a s : Int) (n : Nat) :
    12*total n (sq (ap a s))=
      n*(3*((2*a+((n:Int)-1)*s)*(2*a+((n:Int)-1)*s))+((n:Int)*n-1)*(s*s)) := by
  rw [sumSquares _ _ a s (by intros;rfl)]
  have e := RampEnergy.main a s n n ((n:Int)*s) (2*a+((n:Int)-1)*s) rfl rfl
    (by rw [Int.sub_mul,Int.one_mul];omega)
  rw [e,Int.mul_add (n:Int),Int.mul_left_comm (n:Int) 3]
  rw [Int.add_sub_assoc]
  congr 1
  rw [Int.sub_mul ((n:Int)*n),Int.one_mul,Int.mul_sub]
  congr 1 <;> ac_rfl

theorem project (n b q k c s d y P F : Int) (np : 0<n)
    (kp : 0<k) (dp : 0<q) (ep : 0≤P)
    (cost : q*(k*(d*d)+3*(y*y))≤b*(n*k))
    (mass : 12*P=n*(3*(c*c)+k*(s*s))) (form : 2*F=c*d+s*y) :
    q*(F*F)≤b*P := by
  have g := Int.mul_le_mul_of_nonneg_left (gram k d y c s) (Int.le_of_lt (Int.mul_pos dp np))
  rw [←form,show q*n*(3*(k*(2*F*(2*F))))=12*(n*k)*(q*(F*F)) by
    rw [show (12:Int)=3*2*2 by decide];ac_rfl,
    show q*n*((k*(d*d)+3*(y*y))*(3*(c*c)+k*(s*s)))=
      q*(k*(d*d)+3*(y*y))*(n*(3*(c*c)+k*(s*s))) by ac_rfl,←mass] at g
  have t := Int.mul_le_mul_of_nonneg_right cost (show 0≤12*P by omega)
  rw [show b*(n*k)*(12*P)=12*(n*k)*(b*P) by ac_rfl] at t
  exact Int.le_of_mul_le_mul_left (Int.le_trans g t)
    (Int.mul_pos (by decide) (Int.mul_pos np kp))

#print axioms progression
#print axioms pairSum
#print axioms squares
#print axioms project
end TripleSearch.Lag
