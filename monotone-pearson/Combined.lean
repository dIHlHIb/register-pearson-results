import PacketOverlap
import Calibration
import Packing

/-! Composition for the monotone Pearson reduction. The template data packets
have negative polarity; gate packets on both sides have positive polarity.
The signed relative lag is text-window shift minus the selected pair center. -/
namespace Combined
open PearsonGate

def E (h : Nat) := 4 * Packing.coin h

theorem packet_ramp {h : Nat} (hp : 0<h) (i : Nat) (hi : i≤h) :
    TentPacket.packet h i = (i:Int) := by
  have first : i < 2*h := by omega
  simp only [TentPacket.packet, TentPacket.join, if_pos first]
  by_cases lt : i<h
  · exact TentPacket.tent_up h i lt
  · have eq : i=h := by omega
    subst i
    simpa using TentPacket.tent_down h 0 hp

theorem packet_center (h : Nat) :
    TentLoss.R (TentPacket.packet h) (8*h) 0 = (E h : Int) := by
  have ec := TentPacket.packet_energy h
  have raw : ((3*Packing.coin h : Nat) : Int) = ((2*h^3+h : Nat) : Int) :=
    congrArg Int.ofNat (Packing.coin_formula h)
  simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_pow, Int.cast_ofNat_Int] at raw
  have center : TentLoss.R (TentPacket.packet h) (8*h) 0 =
      TentLoss.energy (TentPacket.packet h) (8*h) := by
    simp [TentLoss.R, TentLoss.energy, TentLoss.shift]
  rw [center]
  simp only [E, Int.natCast_mul, Int.cast_ofNat_Int]
  omega

private theorem energy_pos {h : Nat} (hh : 0<h) : 4≤E h := by
  cases h with
  | zero => omega
  | succ h => simp only [E, Packing.coin]; omega

def score (z : List (Bool × Bool)) (lag : Int) : Int :=
  let h := 16*z.length
  TentLoss.R (TentPacket.packet h) (8*h) lag.natAbs - PacketOverlap.lag z lag

theorem classify (z : List (Bool × Bool)) (lag : Int) (hp : 0<z.length) :
    (score z lag ≤ (E (16*z.length) : Int)-4 ∨ (E (16*z.length) : Int) ≤ score z lag) ∧
    ((E (16*z.length) : Int) ≤ score z lag ↔
      lag=0 ∧ ∀ p ∈ z, ¬(p.1=true ∧ p.2=true)) := by
  have h := PacketOverlap.separate (TentPacket.packet (16*z.length)) (8*(16*z.length))
    z lag hp (by omega) (packet_ramp (by omega))
  dsimp only at h
  rw [packet_center] at h
  exact h

def filler (V E X Y : Nat) := Calibration.extra (9999^2*X) (10000^2) (V+E-4) Y

theorem normalized_decision (z : List (Bool × Bool)) (lag : Int) (hp : 0<z.length)
    (V X Y : Nat) (large : 10^10 ≤ V) (small : E (16*z.length)+4 ≤ V/1000000)
    (hx : V ≤ X ∧ X ≤ V+V/1000000) (hy : V ≤ Y ∧ Y ≤ V+V/1000000) :
    let e := filler V (E (16*z.length)) X Y
    passes 9999 10000 X (Y+e : Nat) ((V : Int)+score z lag) ↔
      lag=0 ∧ ∀ p ∈ z, ¬(p.1=true ∧ p.2=true) := by
  let es := E (16*z.length)
  have pos : 4 ≤ es := energy_pos (by omega)
  let pad := filler V es X Y
  change passes 9999 10000 X (Y+pad : Nat) ((V:Int)+score z lag) ↔ _
  have cal := Calibration.calibrated V es X Y large pos small hx.1 hx.2 hy.1 hy.2
  obtain ⟨_,_,_,low,high⟩ := cal
  change 10000^2*(V+es-4)^2 ≤ (9999^2*X)*(Y+pad) at low
  change (9999^2*X)*(Y+pad) < 10000^2*(V+es)^2 at high
  have low' := Int.ofNat_le.mpr low
  have high' := Int.ofNat_lt.mpr high
  simp only [Nat.pow_two, Int.natCast_mul, Int.natCast_add,
    Int.ofNat_sub (show 4 ≤ V+es by omega), Int.cast_ofNat_Int, Int.mul_assoc] at low' high'
  have base : (V:Int)+(es:Int)-4+4 = (V:Int)+(es:Int) := by omega
  have cls := classify z lag hp
  change (_ ≤ (es:Int)-4 ∨ (es:Int) ≤ _) ∧ ((es:Int) ≤ _ ↔ _) at cls
  have key := gate_four 9999 10000 X (Y+pad : Nat) ((V:Int)+(es:Int)-4)
    ((V:Int)+score z lag) (by simp only [Int.natCast_add]; omega)
    (by rw [base]; simp only [Int.natCast_add]; omega) (by rcases cls.1 with h|h <;> omega)
  rw [key, ← cls.2, base]
  omega

/-- A common positive multiplier on covariance and both variances cancels in
the exact integer predicate. In this application it is the window length. -/
theorem scale (p q x y c w : Int) (hw : 0<w) :
    passes p q (w*x) (w*y) (w*c) ↔ passes p q x y c := by
  unfold passes
  rw [show (p*p)*((w*x)*(w*y)) = (w*w)*((p*p)*(x*y)) by ac_rfl,
      show (q*q)*((w*c)*(w*c)) = (w*w)*((q*q)*(c*c)) by ac_rfl]
  have w2 := Int.mul_pos hw hw
  constructor
  · rintro ⟨hp,hq⟩
    have nonneg : 0 ≤ w := by omega
    have z : w*0 < w*c := by simpa using hp
    exact ⟨Int.lt_of_mul_lt_mul_left z nonneg, Int.lt_of_mul_lt_mul_left hq (by omega)⟩
  · rintro ⟨hp,hq⟩
    exact ⟨Int.mul_pos hw hp, Int.mul_lt_mul_of_pos_left hq w2⟩

/-- The hypotheses below concern only the full global window: inclusion of
complete packets (moments), background energy, both self-energies after
filling, and the decomposition of its true cross term into the selected
pair's signed packet overlaps. No local shape, peak, lag bound, or threshold
bracket is assumed. -/
theorem window_decision (idx : List Int) (b c : Int) (u v : Int → Int)
    (z : List (Bool × Bool)) (lag : Int) (hp : 0<z.length) (len : 0<idx.length)
    (V X Y : Nat) (large : 10^10 ≤ V) (small : E (16*z.length)+4 ≤ V/1000000)
    (hx : V ≤ X ∧ X ≤ V+V/1000000) (hy : V ≤ Y ∧ Y ≤ V+V/1000000)
    (mu : moments idx u) (mv : moments idx v)
    (bg : cov idx (fun i => 4*i) (fun i => 4*i) = (idx.length:Int)*(V:Int))
    (xx : (V:Int)+total idx (fun i => u i*u i) = (X:Int))
    (yy : (V:Int)+total idx (fun i => v i*v i) = (↑(Y+filler V (E (16*z.length)) X Y):Int))
    (cross : total idx (fun i => u i*v i) = score z lag) :
    let x := fun i => 4*i+b+u i
    let y := fun i => 4*i+c+v i
    passes 9999 10000 (cov idx x x) (cov idx y y) (cov idx x y) ↔
      lag=0 ∧ ∀ p ∈ z, ¬(p.1=true ∧ p.2=true) := by
  intro x y
  obtain ⟨xy,ax,byy⟩ := pearson idx b c u v mu mv
  change cov idx x y = _ at xy
  change cov idx x x = _ at ax
  change cov idx y y = _ at byy
  rw [bg, ← Int.mul_add, cross] at xy
  rw [bg, ← Int.mul_add, xx] at ax
  rw [bg, ← Int.mul_add, yy] at byy
  rw [xy,ax,byy,scale (hw := by omega)]
  exact normalized_decision z lag hp V X Y large small hx hy

def width (m d : Nat) := 4000000 + 80*(m*m*(32*(16*d)))
def baseline (w : Nat) := 4*(w^3-w)/3
def preEnergy (V m d ones : Nat) := V + m*E (16*d) + 4*ones

/-- The concrete sizes alone establish the calibration margins. -/
theorem parameter_bounds (m d a b : Nat) (mp : 0<m) (dp : 0<d)
    (ha : a≤m*d) (hb : b≤m*d) :
    let V := baseline (width m d)
    let X := preEnergy V m d a
    let Y := preEnergy V m d b
    10^10 ≤ V ∧ E (16*d)+4 ≤ V/1000000 ∧
      (V ≤ X ∧ X ≤ V+V/1000000) ∧ (V ≤ Y ∧ Y ≤ V+V/1000000) := by
  let h := 16*d
  let W := width m d
  let V := baseline W
  have wb : 4000000 ≤ W := by simp [W,width]
  have w2 := Nat.pow_le_pow_left (show 2 ≤ W by omega) 2
  have w4 := Nat.mul_le_mul_right W w2
  change 4*W ≤ W^2*W at w4
  rw [← Nat.pow_succ] at w4
  change 4*W ≤ W^3 at w4
  have vlow : W^3 ≤ V := by
    apply (Nat.le_div_iff_mul_le (by decide : 0<3)).mpr
    omega
  have big := Nat.pow_le_pow_left wb 3
  change 64000000000000000000 ≤ W^3 at big
  have m2 : m ≤ m*m := Nat.le_mul_of_pos_left m mp
  have embed : 2560*(m*h) ≤ W := calc
    _ ≤ 2560*((m*m)*h) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right h m2)
    _ = 80*(m*m*(32*h)) := by change (80*32)*_ = _; ac_rfl
    _ ≤ W := by simp [W,width,h]
  have cube := Nat.pow_le_pow_left embed 3
  rw [Nat.mul_pow,Nat.mul_pow] at cube
  change 16777216000*(m^3*h^3) ≤ W^3 at cube
  have linear := Nat.mul_le_mul_right (h^3) (Nat.le_pow (a:=m) (by decide : 0<3))
  have hg : d≤h := by dsimp [h]; omega
  have hcube := Nat.le_pow (a:=h) (by decide : 0<3)
  have eco := Packing.coin_formula h
  have eb : E h ≤ 4*h^3 := by unfold E; omega
  have me := Nat.mul_le_mul_left m eb
  rw [show m*(4*h^3) = 4*(m*h^3) by ac_rfl] at me
  have md := Nat.mul_le_mul_left m (Nat.le_trans hg hcube)
  have room : m*E h+4*(m*d) ≤ V/1000000 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0<1000000)).mpr
    omega
  have many := Nat.le_mul_of_pos_left (E h) mp
  have pos := Nat.mul_pos mp dp
  change 10^10 ≤ V ∧ E h+4 ≤ V/1000000 ∧
    (V ≤ V+m*E h+4*a ∧ V+m*E h+4*a ≤ V+V/1000000) ∧
    (V ≤ V+m*E h+4*b ∧ V+m*E h+4*b ≤ V+V/1000000)
  omega

/-- Specialization to the kernel's concrete number of rows, common bit length
and total numbers of set bits. The calibration-size estimates follow internally. -/
theorem concrete_window (idx : List Int) (b c : Int) (u v : Int → Int)
    (m a bOnes : Nat) (z : List (Bool × Bool)) (lag : Int)
    (mp : 0<m) (dp : 0<z.length) (ha : a≤m*z.length) (hb : bOnes≤m*z.length)
    (len : idx.length = width m z.length)
    (mu : moments idx u) (mv : moments idx v) :
    let V := baseline idx.length
    let X := preEnergy V m z.length a
    let Y := preEnergy V m z.length bOnes
    let pad := filler V (E (16*z.length)) X Y
    let x := fun i => 4*i+b+u i
    let y := fun i => 4*i+c+v i
    cov idx (fun i => 4*i) (fun i => 4*i) = (idx.length:Int)*(V:Int) →
    (V:Int)+total idx (fun i => u i*u i) = (X:Int) →
    (V:Int)+total idx (fun i => v i*v i) = (↑(Y+pad):Int) →
    total idx (fun i => u i*v i) = score z lag →
    (passes 9999 10000 (cov idx x x) (cov idx y y) (cov idx x y) ↔
      lag=0 ∧ ∀ p ∈ z, ¬(p.1=true ∧ p.2=true)) := by
  intro V X Y pad x y bg xx yy cross
  have good := parameter_bounds m z.length a bOnes mp dp ha hb
  rw [←len] at good
  obtain ⟨large,small,hx,hy⟩ := good
  exact window_decision idx b c u v z lag dp
    (by rw [len]; unfold width; omega) V X Y large small hx hy mu mv bg xx yy cross

def samples (w : Nat) : List Int := (List.range w).map Int.ofNat

theorem samples_length (w : Nat) : (samples w).length = w := by simp [samples]

private theorem sum_snoc (xs : List Int) (j : Int) : (xs ++ [j]).sum = xs.sum + j := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Int.add_assoc]

private theorem total_next (w : Nat) (f : Int → Int) :
    total (samples (w+1)) f = total (samples w) f + f w := by
  simp [samples,total,List.range_succ,sum_snoc]

private theorem ramp_totals (w : Nat) :
    let idx := samples w
    let n := (w:Int)
    total idx (fun i => 4*i) = 2*n*(n-1) ∧
      3*total idx (fun i => (4*i)*(4*i)) = 8*n*(n-1)*(2*n-1) := by
  induction w with
  | zero => decide
  | succ w ih =>
    obtain ⟨one,two⟩ := ih
    dsimp only
    rw [total_next, total_next, one]
    simp only [Int.natCast_succ, Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub,
      Int.mul_one,Int.one_mul, Int.mul_zero, Int.zero_mul] at two ⊢
    simp only [Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] at two ⊢
    simp only [← Int.mul_assoc] at two ⊢
    omega

private theorem baseline_exact (w : Nat) : 3*baseline w = 4*(w^3-w) := by
  apply Nat.mul_div_cancel'
  induction w with
  | zero => exact ⟨0,rfl⟩
  | succ w ih =>
    obtain ⟨q,hq⟩ := ih
    refine ⟨q+4*(w*w+w),?_⟩
    have pos := Nat.le_pow (a:=w) (by decide : 0<3)
    simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.add_mul,Nat.mul_add,
      Nat.mul_one,Nat.mul_assoc] at pos hq ⊢
    omega

/-- Exact centered covariance numerator of the real slope-four background on
the contiguous indices 0,…,w−1, including w=0 or 1. -/
theorem uniform_baseline (w : Nat) :
    cov (samples w) (fun i => 4*i) (fun i => 4*i) = (w:Int)*(baseline w:Int) := by
  obtain ⟨one,two⟩ := ramp_totals w
  have raw : ((3*baseline w : Nat):Int) = ((4*(w^3-w) : Nat):Int) :=
    congrArg Int.ofNat (baseline_exact w)
  simp only [Int.natCast_mul, Int.cast_ofNat_Int, Int.ofNat_sub
    (Nat.le_pow (a:=w) (by decide : 0<3)), Int.natCast_pow] at raw
  let S := total (samples w) (fun i => 4*i)
  let Q := total (samples w) (fun i => (4*i)*(4*i))
  change S = _ at one
  change 3*Q = _ at two
  have eq : 3*((w:Int)*Q - S*S) = (w:Int)*(3*(baseline w:Int)) := calc
    _ = (w:Int)*(3*Q) - 3*(S*S) := by rw [Int.mul_sub]; congr 1; ac_rfl
    _ = _ := by
      rw [one,two,raw]
      simp only [Int.pow_succ,Int.pow_zero,Int.one_mul,Int.sub_mul,Int.mul_sub,Int.mul_one]
      simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
      simp only [← Int.mul_assoc]
      omega
  rw [show (w:Int)*(3*(baseline w:Int)) = 3*((w:Int)*(baseline w:Int)) by ac_rfl] at eq
  unfold cov
  rw [samples_length]
  change (w:Int)*Q-S*S = _
  omega

/-- On the actual contiguous index grid the construction needs only the two
moment conditions and the three global perturbation products (self, self,
cross). The grid's length, background covariance and calibration estimates
are proved above. -/
theorem uniform_window (b c : Int) (u v : Int → Int)
    (m a bOnes : Nat) (z : List (Bool × Bool)) (lag : Int)
    (mp : 0<m) (dp : 0<z.length) (ha : a≤m*z.length) (hb : bOnes≤m*z.length) :
    let W := width m z.length
    let idx := samples W
    let V := baseline W
    let X := preEnergy V m z.length a
    let Y := preEnergy V m z.length bOnes
    let pad := filler V (E (16*z.length)) X Y
    let x := fun i => 4*i+b+u i
    let y := fun i => 4*i+c+v i
    moments idx u → moments idx v →
    (V:Int)+total idx (fun i => u i*u i) = (X:Int) →
    (V:Int)+total idx (fun i => v i*v i) = (↑(Y+pad):Int) →
    total idx (fun i => u i*v i) = score z lag →
    (passes 9999 10000 (cov idx x x) (cov idx y y) (cov idx x y) ↔
      lag=0 ∧ ∀ p ∈ z, ¬(p.1=true ∧ p.2=true)) := by
  intro W idx V X Y pad x y mu mv xx yy cross
  have len : idx.length = width m z.length := samples_length W
  have step := concrete_window idx b c u v m a bOnes z lag mp dp ha hb len mu mv
  dsimp only at step
  rw [len] at step
  exact step (uniform_baseline W) xx yy cross

#print axioms packet_ramp
#print axioms packet_center
#print axioms classify
#print axioms normalized_decision
#print axioms scale
#print axioms window_decision
#print axioms parameter_bounds
#print axioms concrete_window
#print axioms uniform_baseline
#print axioms uniform_window

end Combined
