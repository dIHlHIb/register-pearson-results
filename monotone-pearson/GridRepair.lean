import GridTriangle
import BinaryYoung
import BoxCertificate

namespace GridSearch
open Coherent CorrelationKernel MarginRaw BlockError Carrier PieceSigns PatternBound PatternBound.Bounded
variable {x y u v a b : Seq} {n i j k w h t e : Nat}

def rem (h : Nat) (x u : Seq) : Seq := fun i => (h:Int)*x i - u i

theorem takeRight (x y v : Seq) (h n : Nat) :
    conv x (rem h y v) n = (h:Int)*conv x y n - conv x v n := by
  rw [asSum,asSum,asSum,←left,←Carrier.sub]
  apply congrSum
  intro j _
  rw [rem,Int.mul_sub,Int.mul_left_comm]

/-- Algebraic identity before rounding. No divisibility by h is assumed. -/
theorem repair (x y u v : Seq) (h n : Nat) :
    ((h*h:Nat):Int)*conv x y n = conv u v n+
       (h:Int)*integ (conv (d x) (rem h y v)) n+
       integ (conv (rem h x u) (d v)) n := by
  rw [←d_conv_left,←d_conv_right,undo,undo,takeRight,
      flip (rem h x u),takeRight,flip v x,flip v u,
      Int.ofNat_mul,Int.mul_assoc,Int.mul_sub]
  omega

def approxGrid (h q t : Nat) (u v : Seq) (p r : Int) :=
  interp h q t (conv u v)+(h:Int)*p+r

theorem certified (x y u v : Seq) (h q t : Nat) (ht : t<h)
    (p r : Int) (P R : Nat)
    (l : (integ (conv (d x) (rem h y (hold h v))) (h*q+t)-p).natAbs≤P)
    (z : (integ (conv (rem h x (hold h u)) (d (hold h v))) (h*q+t)-r).natAbs≤R) :
    (((h*h:Nat):Int)*conv x y (h*q+t)-approxGrid h q t u v p r).natAbs ≤ h*P+R := by
  rw [repair x y (hold h u) (hold h v),triangle h t ht,approxGrid]
  have l' := Nat.mul_le_mul_left h l
  rw [show h=(h:Int).natAbs from rfl,←Int.natAbs_mul,Int.mul_sub] at l'
  simp only [show (h:Int).natAbs=h from rfl] at l'
  omega

open MarginGap

/-- The same endpoint test as the integer Pearson gate, with grid scale h². -/
theorem matching (x y u v : Seq) (h q t : Nat) (ht : t<h)
    (p r : Int) (P R : Nat) (X Y a b : Int)
    (l : (integ (conv (d x) (rem h y (hold h v))) (h*q+t)-p).natAbs≤P)
    (z : (integ (conv (rem h x (hold h u)) (d (hold h v))) (h*q+t)-r).natAbs≤R)
    (agree : test (((h*h:Nat):Int)*a) b (X*Y)
      (6*(approxGrid h q t u v p r-((h*P+R:Nat):Int))) =
        test (((h*h:Nat):Int)*a) b (X*Y) (6*(approxGrid h q t u v p r+((h*P+R:Nat):Int)))) :
    test (((h*h:Nat):Int)*a) b (X*Y) (6*(approxGrid h q t u v p r-((h*P+R:Nat):Int))) =
      test a b (X*Y) (6*conv x y (h*q+t)) := by
  have hp : 0<h := by omega
  simpa using GridGate.confidence (c:=conv x y (h*q+t)) (S:=h*h) (W:=1) (E:=h*P+R) (x:=X) (y:=Y)
    (p:=a) (q:=b) (z:=approxGrid h q t u v p r) (Nat.mul_pos hp hp)
    (by simpa using certified x y u v h q t ht p r P R l z) (by simpa using agree)

#print axioms repair
#print axioms certified
#print axioms matching
end GridSearch
