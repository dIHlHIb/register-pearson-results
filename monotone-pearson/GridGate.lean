import MarginGap
import MarginError
import StrictSandwich

/-! Certified decisions for an integer estimate of scaled covariance.
    The two endpoint tests bracket the true decision unconditionally.
    A separation gap and the grid error budget force both decisions
    to coincide. -/
namespace GridGate
open MarginGap

theorem truth (x y p q c : Int) :
    test p q (x*y) (6*c)=true ↔ PearsonGate.passes p q x y c := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,PearsonGate.passes]
  rw [show q*q*(6*c)*(6*c)=36*(q*q*(c*c)) by rw [show (36:Int)=6*6 by decide]; ac_rfl,
    show 36*p*p*(x*y)=36*(p*p*(x*y)) by ac_rfl]
  omega

theorem sandwich {W S E : Nat} {x y p q c z : Int}
    (sp : 0<S) (approx : ((S:Int)*c-z).natAbs≤W*E) :
    (test ((S:Int)*p) q (x*y) (6*(z-((W*E:Nat):Int)))=true →
      test p q (x*y) (6*c)=true) ∧
    (test p q (x*y) (6*c)=true →
      test ((S:Int)*p) q (x*y) (6*(z+((W*E:Nat):Int)))=true) := by
  simp only [truth]
  exact StrictSandwich.sandwich x y p q c z (W*E:Nat) S (by omega) (by omega) (by omega)

theorem confidence {W S E : Nat} {x y p q c z : Int}
    (sp : 0<S) (approx : ((S:Int)*c-z).natAbs≤W*E)
    (agree : test ((S:Int)*p) q (x*y) (6*(z-((W*E:Nat):Int)))=
      test ((S:Int)*p) q (x*y) (6*(z+((W*E:Nat):Int)))) :
    test ((S:Int)*p) q (x*y) (6*(z-((W*E:Nat):Int)))=test p q (x*y) (6*c) := by
  obtain ⟨left,right⟩ := sandwich (x:=x) (y:=y) (p:=p) (q:=q) sp approx
  rw [←agree] at right
  exact Bool.eq_iff_iff.mpr ⟨left,right⟩

private theorem scaledTest {S : Nat} {x y p q c : Int} (sp : 0<S) :
    test ((S:Int)*p) q (x*y) (6*((S:Int)*c))=test p q (x*y) (6*c) := by
  have ok := confidence (W:=0) (E:=0) (x:=x) (y:=y) (p:=p) (q:=q)
    (c:=c) (z:=(S:Int)*c) sp (by simp) (by simp)
  simpa using ok

private theorem scaledGap {S G p q V C : Int} (sp : 0<S)
    (gap : Gap G p q V C) : Gap G p q (S*S*V) (S*C) := by
  have sq := Int.mul_pos sp sp
  rw [Gap,show G*q*(S*C)*(G*q*(S*C))=S*S*(G*q*C*(G*q*C)) by ac_rfl,
    show 36*(G*p+q)*(G*p+q)*(S*S*V)=S*S*(36*(G*p+q)*(G*p+q)*V) by ac_rfl,
    show 36*(G*p-q)*(G*p-q)*(S*S*V)=S*S*(36*(G*p-q)*(G*p-q)*V) by ac_rfl]
  rcases gap with ⟨pos,high⟩|⟨side,low⟩
  · exact Or.inl ⟨Int.mul_pos sp pos,Int.mul_le_mul_of_nonneg_left high (Int.le_of_lt sq)⟩
  · refine Or.inr ⟨side,?_⟩
    rcases low with neg|bound
    · exact Or.inl (Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt sp) neg)
    · exact Or.inr (Int.mul_le_mul_of_nonneg_left bound (Int.le_of_lt sq))

private theorem energy {W : Nat} {x : Int} (wp : 2≤W)
    (bound : 9*((W:Int)*BlockError.weight W) ≤ 12*x) :
    0<x ∧ (W:Int)*(W:Int)^3 ≤ 2*x := by
  have w : (2:Int)≤(W:Int) := by omega
  have s : (4:Int)≤(W:Int)*(W:Int) :=
    Int.mul_le_mul w w (by decide) (by omega)
  have z := Int.mul_le_mul_of_nonneg_left s (show 0≤(W:Int)*(W:Int) by omega)
  rw [show (W:Int)*W*(W*W)=(W:Int)*(W:Int)^3 by
    simp only [Int.pow_succ,Int.pow_zero,Int.one_mul]; ac_rfl] at z
  unfold BlockError.weight at bound
  rw [Int.mul_sub] at bound
  omega

private theorem small {W S G E : Nat} {c z x : Int} (wp : 2≤W)
    (hx : 9*((W:Int)*BlockError.weight W) ≤12*x)
    (approx : ((S:Int)*c-z).natAbs≤2*W*E) (cap : 4*G*E<S*W^3) :
    (((G:Int)*(6*((S:Int)*c)-6*z)).natAbs:Int)<6*(S:Int)*x := by
  have w := Nat.mul_lt_mul_of_pos_left cap (show 0<W by omega)
  have a := Nat.mul_le_mul_left (2*G) approx
  have b : 2*(G*((S:Int)*c-z).natAbs)<S*(W*W^3) := by
    rw [Nat.mul_assoc 2 G] at a
    rw [show (2*G)*(2*W*E)=W*(4*G*E) by change _=W*((2*2)*G*E); ac_rfl] at a
    rw [show S*(W*W^3)=W*(S*W^3) by ac_rfl]
    exact Nat.lt_of_le_of_lt a w
  have d := Int.mul_le_mul_of_nonneg_left (energy wp hx).2 (show 0≤(S:Int) by omega)
  rw [Int.mul_left_comm (S:Int) 2] at d
  have e := Int.ofNat_lt.mpr b
  simp only [Int.natCast_mul,Int.natCast_pow,show ((2:Nat):Int)=2 by rfl] at e
  rw [←Int.mul_sub,Int.natAbs_mul,Int.natAbs_mul]
  change ((G*(6*((S:Int)*c-z).natAbs):Nat):Int)<_
  rw [Nat.mul_left_comm G 6,Int.natCast_mul,Int.natCast_mul,
    show ((6:Nat):Int)=6 by rfl,Int.mul_assoc]
  omega

theorem stable {W S G E : Nat} {x y p q c z : Int}
    (wp : 2≤W) (sp : 0<S) (gp : 0<G)
    (hx : 9*((W:Int)*BlockError.weight W)≤12*x)
    (hy : 9*((W:Int)*BlockError.weight W)≤12*y)
    (pp : 0≤p) (qp : 0<q) (gap : Gap G p q (x*y) (6*c))
    (approx : ((S:Int)*c-z).natAbs≤2*W*E) (cap : 4*G*E<S*W^3) :
    test ((S:Int)*p) q (x*y) (6*z)=test p q (x*y) (6*c) := by
  have scale : 0<(S:Int) := by omega
  have sq := Int.mul_pos scale scale
  have pos := Int.mul_pos (energy wp hx).1 (energy wp hy).1
  have low := scaledGap scale gap
  rw [Int.mul_left_comm (S:Int) 6] at low
  let d := (G:Int)*(6*((S:Int)*c)-6*z)
  have ax : (d.natAbs:Int)<6*(S:Int)*x := small wp hx approx cap
  have ay : (d.natAbs:Int)<6*(S:Int)*y := small wp hy approx cap
  have err : d*d<36*((S:Int)*S*(x*y)) := by
    calc
      _ = (d.natAbs:Int)*(d.natAbs:Int) := by
        rcases Int.natAbs_eq d with pos|neg
        · rw [←pos]
        · conv => lhs; rw [neg,Int.neg_mul_neg]
      _ ≤ (6*(S:Int)*x)*(d.natAbs:Int) := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt ax) (by omega)
      _ < (6*(S:Int)*x)*(6*(S:Int)*y) := Int.mul_lt_mul_of_pos_left ay (by omega)
      _ = _ := by rw [show (36:Int)=6*6 by decide]; ac_rfl
  have hold := MarginGap.stable (Z:=6*z) (by omega) pp qp (Int.mul_pos sq pos) low err
  have matchScale (v : Int) : test ((S:Int)*p) q (x*y) v=test p q ((S:Int)*S*(x*y)) v := by
    unfold test
    rw [show 36*((S:Int)*p)*(S*p)*(x*y)=36*p*p*((S:Int)*S*(x*y)) by ac_rfl]
  rw [matchScale,←hold,←matchScale,scaledTest sp]

theorem both {W S G E : Nat} {x y p q c z : Int}
    (wp : 2≤W) (sp : 0<S) (gp : 0<G)
    (hx : 9*((W:Int)*BlockError.weight W)≤12*x)
    (hy : 9*((W:Int)*BlockError.weight W)≤12*y)
    (pp : 0≤p) (qp : 0<q) (gap : Gap G p q (x*y) (6*c))
    (approx : ((S:Int)*c-z).natAbs≤W*E) (cap : 4*G*E<S*W^3) :
    test ((S:Int)*p) q (x*y) (6*(z-((W*E:Nat):Int)))=test p q (x*y) (6*c) ∧
    test ((S:Int)*p) q (x*y) (6*(z+((W*E:Nat):Int)))=test p q (x*y) (6*c) := by
  constructor <;> apply stable (E:=E) wp sp gp hx hy pp qp gap _ cap <;>
    rw [Nat.mul_assoc] <;> omega

#print axioms truth
#print axioms sandwich
#print axioms confidence
#print axioms stable
#print axioms both
end GridGate
