import CoherentSharp
namespace Coherent

/-- A square-root comparison without any real arithmetic.
    At least one of the four upper bounds is within the factor C of K. -/
def Reaches (R W H G K C : Nat) :=
  W≤C*K ∨ R*R≤C*K ∨ R*(G*G)≤C*K ∨ (R*R)*(G*G)*H≤(C*K)*(C*K)

theorem quota {r m q b g : Nat}
    (pos : 0<g) (size : m≤g*g) (upper : m≤r) (bp : 0<b) (mp : 0<m)
    (root : b*(m*m)≤r*(g*g))
    (ceil : (q-1)*(g*g)<b*m) (pay : b*m≤q*(g*g)) :
    0<q ∧ q≤b ∧ q*m≤2*r := by
  have qp : 0<q := by
    have := Nat.mul_pos bp mp
    by_cases z : q=0
    · rw [z,Nat.zero_mul] at pay; omega
    omega
  have small : q≤b := by
    apply Nat.le_of_not_gt; intro h
    have := Nat.mul_le_mul_right (g*g) (show b≤q-1 by omega)
    have := Nat.mul_le_mul_left b size
    omega
  have gg := Nat.mul_pos pos pos
  have a := Nat.mul_le_mul_right m (Nat.le_of_lt ceil)
  rw [show (q-1)*(g*g)*m=(q-1)*m*(g*g) by ac_rfl,Nat.mul_assoc b] at a
  have lower := Nat.le_of_mul_le_mul_right (Nat.le_trans a root) gg
  rw [Nat.sub_mul,Nat.one_mul] at lower
  omega

theorem selector {R W H G r b g m : Nat}
    (rp : 0<r) (mp : 0<m) (room : W≤8*r ∨ R≤32*r)
    (precision : G≤10*g) (spread : b=1 ∨ H*b≤8*r)
    (saturate : W≤8*(r*m) ∨ m=r ∨ m=g*g ∨ r*(g*g)<b*((m+1)*(m+1))) :
    Reaches R W H G (r*m) 3200 := by
  unfold Reaches
  have k := Nat.mul_le_mul_left r (show 1≤m by omega)
  rw [Nat.mul_one] at k
  rcases room with h|h
  · omega
  have rr := Nat.mul_le_mul h h
  rw [show 32*r*(32*r)=1024*(r*r) by change _=32*32*(r*r); ac_rfl] at rr
  have gg := Nat.mul_le_mul precision precision
  rw [show 10*g*(10*g)=100*(g*g) by change _=10*10*(g*g); ac_rfl] at gg
  by_cases a : r≤m
  · have := Nat.mul_le_mul_left r a
    omega
  by_cases c : g*g≤m
  · have z := Nat.mul_le_mul h (Nat.le_trans gg (Nat.mul_le_mul_left _ c))
    rw [show 32*r*(100*m)=3200*(r*m) by change _=32*100*(r*m); ac_rfl] at z
    omega
  rcases saturate with t|t|t|t
  · omega
  · omega
  · omega
  rcases spread with e|e
  · rw [e,Nat.one_mul] at t
    have := Nat.mul_le_mul (show m+1≤r by omega) (show m+1≤g*g by omega)
    omega
  have mm := Nat.mul_le_mul (show m+1≤2*m by omega) (show m+1≤2*m by omega)
  rw [show 2*m*(2*m)=4*(m*m) by change _=2*2*(m*m); ac_rfl] at mm
  have u := Nat.mul_le_mul_left H (Nat.le_of_lt t)
  rw [show H*(r*(g*g))=r*(H*(g*g)) by ac_rfl,←Nat.mul_assoc H b] at u
  have v := Nat.mul_le_mul e mm
  rw [show 8*r*(4*(m*m))=r*(32*(m*m)) by change _=r*(8*4*(m*m)); ac_rfl] at v
  have z := Nat.le_of_mul_le_mul_left (Nat.le_trans u v) rp
  have j := Nat.mul_le_mul_left H gg
  rw [Nat.mul_left_comm H 100] at j
  have hz := Nat.mul_le_mul rr (show H*(G*G)≤3200*(m*m) by omega)
  right; right; right
  calc
    _ = (R*R)*(H*(G*G)) := by ac_rfl
    _ ≤ _ := hz
    _ ≤ 3200*(r*r)*(3200*(m*m)) := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (by decide : 1024≤3200))
    _ = _ := by ac_rfl

#print axioms quota
#print axioms selector
end Coherent
