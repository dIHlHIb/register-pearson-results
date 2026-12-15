import GridMass
import BinaryYoung
import BoxCertificate

namespace GridSearch
open Coherent CorrelationKernel MarginRaw BlockError Carrier PieceSigns PatternBound PatternBound.Bounded
variable {x y u v a b : Seq} {n i j k w h t e : Nat}

def effort (h k l : Nat) (x y : Seq) :=
  (h:Int)*lengthTV x (h*l)*errorMass h k y +
    errorMass h l x*lengthTV (blocks h y) k

theorem payBoth (H F R E V Y : Int) (r : 0≤R)
    (tx : R ≤ 2*(H*(H*F))) (ty : E*E ≤ 64*(H*H)*Y) (tv : V*V ≤ 144*Y) :
    (H*F*E+R*V)*(H*F*E+R*V) ≤ 1280*(H*H*(H*H))*(F*F)*Y := by
  have a : H*F*E*(H*F*E) ≤ 64*(H*H*(H*H))*(F*F)*Y := by
    rw [show H*F*E*(H*F*E)=(H*F*(H*F))*(E*E) by ac_rfl]
    apply Int.le_trans (Int.mul_le_mul_of_nonneg_left ty (RampEnergy.sqn _))
    apply (fun {u v : Int} (a : u=v) => (show u≤v by rw [a]; exact Int.le_refl _))
    ac_rfl
  have b : R*V*(R*V) ≤ 576*(H*H*(H*H))*(F*F)*Y := by
    rw [show R*V*(R*V)=R*R*(V*V) by ac_rfl]
    have w := Int.mul_le_mul tx tx r (by omega)
    apply Int.le_trans (Int.mul_le_mul w tv (RampEnergy.sqn _) (RampEnergy.sqn _))
    apply (fun {u v : Int} (a : u=v) => (show u≤v by rw [a]; exact Int.le_refl _))
    rw [show (576:Int)=2*2*144 by decide]
    ac_rfl
  generalize H*F*E=m at a ⊢
  generalize R*V=n at b ⊢
  have c := RampEnergy.sqn (m-n)
  simp only [Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,Int.mul_comm n m,
    Int.mul_assoc (64:Int),Int.mul_assoc (576:Int),Int.mul_assoc (1280:Int)] at a b c ⊢
  omega

theorem loadBound {s : Nat} (x y : Seq) (l : Nat) (hp : 0<h) (sp : 0<s)
    (p : Parts y (h*k+1) s) (tail : blocks h y k=0) (stop : y (h*k)=0) :
    let F := lengthTV x (h*l)
    let H := (h:Int)
    effort h k l x y*effort h k l x y ≤
      1280*(H*H*(H*H))*(F*F)*(H*s*total (h*k) (sq y)) := by
  obtain ⟨r,t⟩ := prices y hp sp p tail stop
  exact payBoth _ _ _ _ _ _ (nonneg _ _ (fun _ _ => nn _))
    (textMass x hp l) r t

/-- W is the window length, X the least W-scaled text variance, Y
    the squared norm of the centered integer template. J bounds the two
    mass-to-budget quotients. The ratio hypothesis is written squared. -/
theorem balance {J W H F S G X Y C : Int}
    (wp : 0<W) (hp : 0<H) (xp : 0<X) (yp : 0<Y)
    (work : J*J*(H*H*(H*H))*X*Y ≤ 256*(G*G)*W*(C*C))
    (load : C*C ≤ 1280*(H*H*(H*H))*(F*F)*(H*S*Y))
    (choice : F*F*S*(G*G)*(H*H*H) ≤ W*X) :
    J*H ≤ 573*W := by
  have p := Int.mul_le_mul_of_nonneg_left load
    (Int.mul_nonneg (Int.mul_nonneg (by decide : (0:Int)≤256) (RampEnergy.sqn G)) (Int.le_of_lt wp))
  let B := H*H*(H*H)*X*Y
  have z : 0<B := Int.mul_pos (Int.mul_pos
    (Int.mul_pos (Int.mul_pos hp hp) (Int.mul_pos hp hp)) xp) yp
  apply squareBound (by omega)
  apply Int.le_of_mul_le_mul_left _ z
  have a := Int.mul_le_mul_of_nonneg_right (Int.le_trans work p) (RampEnergy.sqn H)
  have b := Int.mul_le_mul_of_nonneg_left choice (Int.le_of_lt
    (Int.mul_pos (Int.mul_pos (Int.mul_pos (by decide : (0:Int)<327680) wp)
        (Int.mul_pos (Int.mul_pos hp hp) (Int.mul_pos hp hp))) yp))
  calc
    _ = J*J*(H*H*(H*H))*X*Y*(H*H) := by unfold B; ac_rfl
    _ ≤ _ := a
    _ = 327680*W*(H*H*(H*H))*Y*(F*F*S*(G*G)*(H*H*H)) := by
      rw [show (327680:Int)=256*1280 by decide]; ac_rfl
    _ ≤ _ := b
    _ = B*(327680*(W*W)) := by unfold B; ac_rfl
    _ ≤ B*(573*W*(573*W)) := by
      apply Int.mul_le_mul_of_nonneg_left _ (Int.le_of_lt z)
      rw [show 573*W*(573*W)=328329*(W*W) by
        rw [show (328329:Int)=573*573 by decide]; ac_rfl]
      exact Int.mul_le_mul_of_nonneg_right (by decide) (RampEnergy.sqn _)

#print axioms loadBound
#print axioms balance
end GridSearch
