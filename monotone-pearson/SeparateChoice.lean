import SeparateScale
namespace Separate
open Coherent CorrelationKernel MarginRaw BlockError Pulses
variable {r s W H G S a b h g m q : Nat}


private theorem cap (P : Nat → Prop) (S : Nat) (s : 0<S) (base : P 1) :
    ∃ m, 0<m ∧ m≤S ∧ P m ∧ (m=S ∨ ¬P (m+1)) := by
  induction S with
  | zero => omega
  | succ t ih =>
    by_cases h : P (t+1)
    · exact ⟨t+1,by omega,by omega,h,.inl rfl⟩
    have pos : 0<t := by
      by_cases q : t=0
      · subst t; contradiction
      omega
    obtain ⟨m,u,v,p,e⟩ := ih pos
    exact ⟨m,u,by omega,p,.inr (by rcases e with rfl|w <;> assumption)⟩

theorem chooseBlocks (ap : 0<a) (hp : 0<h) (Hh : H≤4*h) (t : a≤h*S) :
    ∃ b, 0<b ∧ b≤a ∧ b≤S ∧ a≤h*b ∧ (b=1 ∨ H*b≤8*a) := by
  let j := (a-1)/h
  have lt := Nat.div_mul_le_self (a-1) h
  change j*h≤_ at lt
  have reach : a≤(j+1)*h := by
    have := Nat.mod_lt (a-1) hp
    have eq := Nat.div_add_mod (a-1) h
    rw [Nat.mul_comm h] at eq
    rw [Nat.succ_mul]; unfold j; omega
  have low := Nat.mul_le_mul_left j hp
  rw [Nat.mul_one] at low
  have room : j<S := by
    apply Nat.lt_of_not_ge
    intro big
    have := Nat.mul_le_mul_right h big
    rw [Nat.mul_comm h] at t
    omega
  refine ⟨j+1,Nat.succ_pos _,by omega,by omega,by rwa [Nat.mul_comm h],?_⟩
  by_cases z : j=0
  · left; omega
  have e := Nat.mul_le_mul Hh (show j+1≤2*j by omega)
  rw [show 4*h*(2*j)=8*(j*h) by change _=4*2*(j*h); ac_rfl] at e
  right; omega

theorem parameters (hr : 8≤r) (hs : 9≤s) (width : 4≤W) (st : 1≤H) (pg : 5≤G) :
    ∃ S h g a b m q, Choice r s W H G S h g a b m q := by
  let S := s/9
  let h := max 1 (H-3)
  let g := G/5
  let a := min (r/8) (min (W/4) (S*h*(g*g)))
  have sp : 0<S := by unfold S; omega
  have hp : 0<h := by unfold h; omega
  have grow : H≤4*h := by unfold h; omega
  have gp : 0<g := by unfold g; omega
  have gg := Nat.mul_pos gp gp
  have full := Nat.mul_pos (Nat.mul_pos sp hp) gg
  have ap : 0<a := by unfold a; omega
  have small : a≤S*h*(g*g) := by unfold a; omega
  have range : a≤h*(S*(g*g)) := by rwa [Nat.mul_left_comm,←Nat.mul_assoc]
  obtain ⟨b,bp,fit,allowed,span,tight⟩ := chooseBlocks ap hp grow range
  have length : 4*a≤W := by unfold a; omega
  let valid := fun j => j≤g*g ∧ 4*a*j≤W ∧ b*(j*j)≤S*(g*g)
  have first : valid 1 := by unfold valid; simp; omega
  obtain ⟨m,mp,ms,⟨mg,space,rad⟩,stop⟩ := cap valid S sp first
  let q := (b*m-1)/(g*g)+1
  have lt : (q-1)*(g*g)<b*m := by
    have := Nat.mul_pos bp mp
    rw [show q-1=(b*m-1)/(g*g) by unfold q; exact Nat.add_sub_cancel _ _]
    have := Nat.div_mul_le_self (b*m-1) (g*g)
    omega
  have pay : b*m≤q*(g*g) := by
    have := Nat.mod_lt (b*m-1) gg
    have eq := Nat.div_add_mod (b*m-1) (g*g)
    rw [Nat.mul_comm (g*g)] at eq
    unfold q
    rw [Nat.succ_mul]; omega
  obtain ⟨qp,sm,temp⟩ := quota gp mg ms bp mp rad lt pay
  have wd : 4*a*(m+1)≤8*(a*m) := calc
    _ ≤ 4*a*(2*m) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by change _=4*2*(a*m); ac_rfl
  refine ⟨S,h,g,a,b,m,q,ap,mp,gp,qp,by unfold g; omega,sm,fit,by unfold a; omega,
    by unfold S at temp; omega,space,pay,span,by unfold h; omega,by unfold a; omega,
    by unfold S; omega,by unfold g; omega,grow,tight,?_⟩
  unfold valid at stop
  omega

#print axioms parameters

end Separate
