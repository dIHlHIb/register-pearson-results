import IntersectionSignal

/-! A version in which the normalized covariance threshold stays at
least one unscaled inner-product unit from either class of scores. -/
namespace Buffered
open Placed Combined

private theorem plusTwo (x : Nat) : (x+2)^2=x^2+4*x+4 := by
  simp only [Nat.pow_two,Nat.mul_add,Nat.add_mul]
  omega

theorem rounding (V L X Y : Nat) (large : 10^10 ≤ V)
    (lp : 4≤L) (cap : L+5≤V/1000000)
    (xl : V≤X) (xh : X≤V+V/1000000) (yl : V≤Y) (yh : Y≤V+V/1000000) :
    let c := V+L-3
    let A := 9999^2*X
    let B := 10000^2
    let e := filler V (L+1) X Y
    e%4=0 ∧ e≤V/4500 ∧ B*c^2≤A*(Y+e) ∧ A*(Y+e)<B*(c+2)^2 := by
  intro c A B e
  have eq : V+(L+1)-4=c := by unfold c; omega
  have b := Calibration.bounds V (L+1) X Y large (by omega) cap xl xh yl yh
  dsimp only at b
  rw [eq] at b
  have lo : A*Y<B*c^2 := b.2.1
  have pos : 0<A := b.1
  have ele : e≤V/4500 := by unfold e filler; rw [eq]; exact b.2.2.2
  have credit : e=4*((B*c^2-A*Y+4*A-1)/(4*A)) := by
    unfold e filler Calibration.extra
    rw [eq]
  have room : A≤B*c := by
    change 99980001*X≤100000000*c
    unfold c
    omega
  have qr := Nat.div_add_mod (B*c^2-A*Y+4*A-1) (4*A)
  have rem := Nat.mod_lt (B*c^2-A*Y+4*A-1) (show 0<4*A by omega)
  have z : A*(Y+e)=A*Y+4*A*((B*c^2-A*Y+4*A-1)/(4*A)) := by
    rw [Nat.mul_add,credit,Nat.mul_left_comm A 4,← Nat.mul_assoc 4 A]
  have id : B*(c+2)^2=B*c^2+4*(B*c)+4*B := by
    rw [plusTwo,Nat.mul_add,Nat.mul_add,Nat.mul_left_comm B 4,Nat.mul_comm B 4]
  exact ⟨by rw [credit]; omega,ele,by omega,by omega⟩

theorem data (m d H : Nat) (mp : 0<m) (dp : 0<d) (small : H≤d) :
    let W := width m (10*d)
    let V := baseline W
    let X := preEnergy V m (10*d) (m*(2*d))
    let L := E (16*(10*d))-4*H
    let e := filler V (L+1) X X
    let c := V+L-3
    (∃ hs, Packing.Greedy hs ∧ 4*Packing.budget hs=e ∧
      12*span m (10*d)+8*hs.sum≤W ∧ hs.length≤W.log2+21856) ∧
      10000^2*c^2≤9999^2*X*(X+e) ∧ 9999^2*X*(X+e)<10000^2*(c+2)^2 := by
  intro W V X L e c
  have ok : m*(2*d)≤m*(10*d) := Nat.mul_le_mul_left m (by omega)
  obtain ⟨vl,_,⟨xl,xh⟩,_⟩ := parameter_bounds m (10*d) _ _ mp (by omega) ok ok
  have sz : V+m*E (16*(10*d))+4*(m*(2*d)) ≤ V+V/1000000 := xh
  have enough : L+5≤V/1000000 := by
    have := Nat.le_mul_of_pos_left (E (16*(10*d))) mp
    have := Nat.le_mul_of_pos_left (2*d) mp
    unfold L
    omega
  have lp : 4≤L := by
    have := Packing.coin_formula (16*(10*d))
    have := Nat.le_pow (a:=16*(10*d)) (by decide : 0<3)
    unfold L E
    omega
  obtain ⟨four,pay,low,high⟩ := rounding V L X X vl lp enough xl xh xl xh
  have var : 3*V≤4*W^3 := by unfold V baseline; omega
  exact ⟨Packing.pack_with_log _ _ _ _ rfl var pay four,low,high⟩

#print axioms rounding
#print axioms data
end Buffered
