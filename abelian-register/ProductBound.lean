import LossFrontier
/-! Sharp product bound and exact parameter families. -/
namespace ProductBound
open Counting RegisterLower Register

theorem point (n r b t : Nat) :
    2*(b*t*(n+1)) ≤ b*b*(n/(r+1)+1)+t*t*(n+1)*(r+1) := by
  have fit : n+1 ≤ (n/(r+1)+1)*(r+1) := by
    have rem := Nat.mod_lt n (show 0<r+1 by omega)
    have id := Nat.mod_add_div n (r+1)
    rw [Nat.succ_mul, Nat.mul_comm (n/(r+1))]
    omega
  apply am
  have e := Nat.mul_le_mul_left (b*b*t*t*(n+1)) fit
  calc
    _ = b*b*t*t*(n+1)*(n+1) := by ac_rfl
    _ ≤ b*b*t*t*(n+1)*((n/(r+1)+1)*(r+1)) := e
    _ = _ := by ac_rfl

theorem lowerBound (t n D M : Nat) (ht : 0<t) (h : Feasible t n D M) :
    t*t*(n+1) ≤ (t+2*D)*(M-1+t) := by
  obtain ⟨r,_,spend,cap⟩ := LossFrontier.certificate t n D M h
  let b := t+2*D
  have bp : 0<b := by unfold b; omega
  have s := Counting.mono t _ _ (fun i _ => point n (r i) b t)
  rw [Counting.const,Counting.add,scale,scale,Counting.add,Counting.add,
    Counting.const,Nat.mul_one] at s
  have top := Nat.mul_le_mul_left (b*b) (Nat.add_le_add_right cap t)
  have bot := Nat.mul_le_mul_left (t*t*(n+1)) (show count t r+t ≤ b by unfold b; omega)
  rw [show t*(2*(b*t*(n+1))) = 2*(b*(t*t*(n+1))) by ac_rfl] at s
  rw [Nat.mul_comm _ b] at bot
  apply Nat.le_of_mul_le_mul_left _ bp
  change _ ≤ b*(b*(M-1+t))
  rw [← Nat.mul_assoc b b]
  omega

/-- Exact equality on every rectangular quantization family, all t.
    The inverse inequality lets the user ask for a minimum error as well. -/
theorem rectangle (t n D g l : Nat) (ht : 0<t) (gp : 0<g)
    (side : n+1=g*(l+1)) (radius : 2*D=t*(g-1)) :
    Optimal t n D (t*l+1) := by
  have div : n/g=l := by
    have up : n/g<l+1 := (Nat.div_lt_iff_lt_mul gp).mpr (by rw [Nat.mul_comm]; omega)
    rw [Nat.mul_add,Nat.mul_one] at side
    have low : l≤n/g := (Nat.le_div_iff_mul_le gp).mpr (by rw [Nat.mul_comm]; omega)
    omega
  constructor
  · have fit := DetUpper.floor_protocol t n D t g (by omega) gp
      (by rw [Nat.sub_self,Nat.zero_mul,Nat.add_zero,radius]; omega)
    rw [div] at fit
    exact implements ⟨by omega,_,_,fit⟩
  · intro M h
    have u := lowerBound t n D M ht h
    have b : t+2*D = t*g := by
      rw [radius,Nat.add_comm t,show t*(g-1)+t = t*g by
        calc _ = t*(g-1)+t*1 := by rw [Nat.mul_one]
             _ = _ := by rw [← Nat.mul_add,show g-1+1=g by omega]] <;> omega
    rw [side,b,show t*t*(g*(l+1))=t*g*(t*(l+1)) by ac_rfl] at u
    have v := Nat.le_of_mul_le_mul_left u (Nat.mul_pos ht gp)
    rw [Nat.mul_add,Nat.mul_one] at v
    have := nonempty h
    omega

#print axioms lowerBound
#print axioms rectangle
end ProductBound

