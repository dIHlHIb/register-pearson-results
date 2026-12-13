import Combined

/-! The calibrated fixed Pearson threshold tests any prescribed intersection
bound strictly below the vector length. -/
namespace Placed
open Combined PearsonGate

private theorem markBound (d H : Nat) (small : H<d) : 4*H+4 ≤ E (16*d) := by
  have coin := Packing.coin_formula (16*d)
  have cube := Nat.le_pow (a:=16*d) (by decide : 0<3)
  unfold E
  omega

theorem threshold_classify (z : List (Bool × Bool)) (lag : Int) (H : Nat)
    (small : H<z.length) :
    let e := E (16*z.length)-4*H
    (score z lag ≤ (e:Int)-4 ∨ (e:Int) ≤ score z lag) ∧
    ((e:Int) ≤ score z lag ↔ lag=0 ∧ OVGate.hits z≤H) := by
  intro e
  have mark := markBound z.length H small
  have cast : (e:Int)=(E (16*z.length):Int)-4*(H:Int) := by
    unfold e
    rw [Int.ofNat_sub (by omega)]
    simp
  rw [cast]
  by_cases center : lag=0
  · subst lag
    have value : score z 0 = (E (16*z.length):Int)-4*(OVGate.hits z:Int) := by
      simp [score,packet_center,PacketOverlap.center]
    rw [value]
    omega
  · have bound := TentLoss.gated (TentPacket.packet (16*z.length)) (8*(16*z.length))
        z.length lag.natAbs (-PacketOverlap.lag z lag) (by omega) (by omega)
        (packet_ramp (by omega)) (PacketOverlap.extra z lag).1
    rw [packet_center] at bound
    dsimp only [score]
    omega

theorem threshold_pad (m d a b H : Nat) (mp : 0<m) (dp : 0<d)
    (ha : a≤m*d) (hb : b≤m*d) (small : H<d) :
    let V := baseline (width m d)
    let X := preEnergy V m d a
    let Y := preEnergy V m d b
    let e := filler V (E (16*d)-4*H) X Y
    e%4=0 ∧ e≤V/4500 := by
  intro V X Y e
  obtain ⟨large,cap,⟨xl,xh⟩,⟨yl,yh⟩⟩ := parameter_bounds m d a b mp dp ha hb
  have mark := markBound d H small
  have cal := Calibration.calibrated V (E (16*d)-4*H) X Y large (by omega)
    (by dsimp [V]; omega) xl xh yl yh
  exact ⟨cal.2.1,cal.2.2.1⟩

/-- Calibrated comparison for any score outside the four-unit open gap. -/
theorem threshold_compare (m d a b H : Nat) (s : Int) (mp : 0<m) (dp : 0<d)
    (ha : a≤m*d) (hb : b≤m*d) (small : H<d) :
    let V := baseline (width m d)
    let X := preEnergy V m d a
    let Y := preEnergy V m d b
    let mark := E (16*d)-4*H
    let pad := filler V mark X Y
    (s≤(mark:Int)-4 ∨ (mark:Int)≤s) →
      (passes 9999 10000 X (Y+pad : Nat) ((V:Int)+s) ↔ (mark:Int)≤s) := by
  intro V X Y mark pad separated
  obtain ⟨large,cap,⟨xl,xh⟩,⟨yl,yh⟩⟩ := parameter_bounds m d a b mp dp ha hb
  have bound := markBound d H small
  have pos : 4≤mark := by dsimp [mark]; omega
  have cal := Calibration.calibrated V mark X Y large pos
    (by dsimp [mark,V]; omega) xl xh yl yh
  obtain ⟨_,_,_,low,high⟩ := cal
  change 10000^2*(V+mark-4)^2 ≤ (9999^2*X)*(Y+pad) at low
  change (9999^2*X)*(Y+pad) < 10000^2*(V+mark)^2 at high
  have low' := Int.ofNat_le.mpr low
  have high' := Int.ofNat_lt.mpr high
  simp only [Nat.pow_two,Int.natCast_mul,Int.natCast_add,
    Int.ofNat_sub (show 4≤V+mark by omega),Int.cast_ofNat_Int,Int.mul_assoc] at low' high'
  have base : (V:Int)+(mark:Int)-4+4=(V:Int)+(mark:Int) := by omega
  have gate := gate_four 9999 10000 X (Y+pad : Nat) ((V:Int)+(mark:Int)-4)
    ((V:Int)+s) (by simp only [Int.natCast_add]; omega)
    (by rw [base]; simp only [Int.natCast_add]; omega) (by omega)
  rw [gate,base]
  omega

theorem threshold_window (b c : Int) (u v : Int → Int)
    (m a bOnes : Nat) (z : List (Bool × Bool)) (lag : Int) (H : Nat)
    (small : H<z.length) (mp : 0<m) (dp : 0<z.length)
    (ha : a≤m*z.length) (hb : bOnes≤m*z.length) :
    let W := width m z.length
    let idx := samples W
    let V := baseline W
    let X := preEnergy V m z.length a
    let Y := preEnergy V m z.length bOnes
    let pad := filler V (E (16*z.length)-4*H) X Y
    let x := fun i => 4*i+b+u i
    let y := fun i => 4*i+c+v i
    moments idx u → moments idx v →
    (V:Int)+total idx (fun i => u i*u i) = (X:Int) →
    (V:Int)+total idx (fun i => v i*v i) = (↑(Y+pad):Int) →
    total idx (fun i => u i*v i) = score z lag →
    (passes 9999 10000 (cov idx x x) (cov idx y y) (cov idx x y) ↔
      lag=0 ∧ OVGate.hits z≤H) := by
  intro W idx V X Y pad x y mu mv xx yy cross
  obtain ⟨xy,ax,ay⟩ := pearson idx b c u v mu mv
  change cov idx x y = _ at xy
  change cov idx x x = _ at ax
  change cov idx y y = _ at ay
  have len : idx.length=W := samples_length W
  have pos : 0<(W:Int) := by dsimp [W,width]; omega
  rw [len,uniform_baseline,← Int.mul_add,cross] at xy
  rw [len,uniform_baseline,← Int.mul_add,xx] at ax
  rw [len,uniform_baseline,← Int.mul_add,yy] at ay
  rw [xy,ax,ay,scale (hw:=pos)]
  have cls := threshold_classify z lag H small
  exact (threshold_compare m z.length a bOnes H _ mp dp ha hb small cls.1).trans cls.2

#print axioms threshold_classify
#print axioms threshold_pad
#print axioms threshold_compare
#print axioms threshold_window
end Placed
