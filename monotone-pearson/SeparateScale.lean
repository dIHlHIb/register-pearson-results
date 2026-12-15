import CoherentScale
namespace Separate
open Coherent CorrelationKernel MarginRaw BlockError Pulses
variable {r s W H G S a b h g m q : Nat}


/-- One of the five constraints lies within a factor C of the attained output. -/
def Reaches (r s W H G K C : Nat) :=
  W≤C*K ∨ r*s≤C*K ∨ r*(G*G)≤C*K ∨ s*H*(G*G)≤C*K ∨
    r*s*H*(G*G)≤(C*K)*(C*K)

structure Choice (r s W H G S h g a b m q : Nat) : Prop where
  active : 0<a
  pos : 0<m
  steep : 0<g
  tests : 0<q
  precision : 5*g≤G
  small : q≤b
  fit : b≤a
  text : 6*a+1≤r
  template : 4*(q*m)+1≤s
  space : 4*a*m≤W
  paid : b*m≤q*(g*g)
  spread : a≤h*b
  levels : h=1 ∨ h+3≤H
  room : r≤16*a ∨ W≤8*a ∨ a=S*h*(g*g)
  coarse : s≤18*S
  frequency : G≤10*g
  stages : H≤4*h
  tight : b=1 ∨ H*b≤8*a
  full : m=S ∨ m=g*g ∨ W≤8*(a*m) ∨ S*(g*g)<b*((m+1)*(m+1))

theorem Choice.reaches (w : Choice r s W H G S h g a b m q) :
    Reaches r s W H G (a*m) 10000 := by
  have mp := w.pos
  have ap := w.active
  have sz := w.coarse
  have k := Nat.mul_le_mul_left a (show 1≤m by omega)
  rw [Nat.mul_one] at k
  have gg := Nat.mul_le_mul w.frequency w.frequency
  rw [show 10*g*(10*g)=100*(g*g) by change _=10*10*(g*g); ac_rfl] at gg
  unfold Reaches
  rcases w.room with small|limited|eq
  case inr.inl => omega
  case inr.inr =>
    have big := Nat.mul_le_mul (Nat.mul_le_mul sz w.stages) gg
    rw [show 18*S*(4*h)*(100*(g*g))=7200*a by
      rw [eq]; change _=18*4*100*(S*h*(g*g)); ac_rfl] at big
    omega
  have rs := Nat.mul_le_mul small sz
  rw [show 16*a*(18*S)=288*(a*S) by change _=16*18*(a*S); ac_rfl] at rs
  rcases w.full with z|z|z|z
  · rw [z]; omega
  · have u := Nat.mul_le_mul small gg
    rw [show 16*a*(100*(g*g))=1600*(a*(g*g)) by change _=16*100*(a*(g*g)); ac_rfl] at u
    rw [z]; omega
  · omega
  rcases w.tight with one|hb
  · rw [one,Nat.one_mul] at z
    by_cases u : m<S
    · by_cases v : m<g*g
      · exact (Nat.not_le_of_gt z (Nat.mul_le_mul u v)).elim
      have t := Nat.mul_le_mul small (Nat.le_trans gg (Nat.mul_le_mul_left 100 (show g*g≤m by omega)))
      rw [show 16*a*(100*m)=1600*(a*m) by change _=16*100*(a*m); ac_rfl] at t
      omega
    have := Nat.mul_le_mul_left a (show S≤m by omega)
    omega
  have mm := Nat.mul_le_mul (show m+1≤2*m by omega) (show m+1≤2*m by omega)
  rw [show 2*m*(2*m)=4*(m*m) by change _=2*2*(m*m); ac_rfl] at mm
  have cap := Nat.mul_le_mul_left H (Nat.le_of_lt z)
  rw [←Nat.mul_assoc H b] at cap
  have v := Nat.mul_le_mul hb mm
  rw [show 8*a*(4*(m*m))=32*(a*(m*m)) by change _=8*4*(a*(m*m)); ac_rfl] at v
  have goal := Nat.mul_le_mul (Nat.mul_le_mul_right H rs) gg
  rw [show 288*(a*S)*H*(100*(g*g))=28800*(a*(H*(S*(g*g)))) by
    change _=288*100*(a*(H*(S*(g*g)))); ac_rfl] at goal
  have bound := Nat.mul_le_mul_left a (show H*(S*(g*g))≤32*(a*(m*m)) by omega)
  rw [show a*(32*(a*(m*m)))=32*(a*m*(a*m)) by ac_rfl] at bound
  rw [show 10000*(a*m)*(10000*(a*m))=100000000*(a*m*(a*m)) by
    change _=10000*10000*(a*m*(a*m)); ac_rfl]
  omega

#print axioms Choice.reaches

end Separate
