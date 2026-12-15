import CoherentPower
namespace Coherent
open BlockError CorrelationKernel Pulses MarginRaw

theorem norm {P m r S q b i : Nat} (len : P=2*m) (pos : 0<P)
    (qp : 0<q) (qfit : q≤b) (fit : b≤r) (hi : i<r*P) (room : r*P≤S) :
    let W := S+q*P
    let x := shift (spaced S P q b) i
    let z := (W:Int)*((b:Int)*sq (A b) (i/P))
    0<cov W x x ∧ z≤8*cov W x x ∧ cov W x x≤3*z ∧
      (i/P<b → cov W x x=(W:Int)*(q+b-1)-(q+b-1:Int)*(q+b-1)) := by
  let W := S+q*P
  let x := shift (spaced S P q b) i
  let j := i/P
  have small : j<r := (Nat.div_lt_iff_lt_mul pos).mpr hi
  have cap : 2*((b-1-j:Nat)+(j+q))≤W := by
    have a := Nat.mul_le_mul_left r (show 2≤P by omega)
    have c := Nat.mul_le_mul_left q (show 2≤P by omega)
    unfold W; omega
  have wp : (0:Int)<W := by unfold W; omega
  have first : total W x=((b-1-j:Nat):Int)+total (j+q) (heights q b) :=
    windowTotal pos b q i (Nat.le_trans fit ((Nat.le_div_iff_mul_le pos).mpr room)) (by omega) id rfl rfl
  have second : total W (fun k => x k*x k)=raw q b j :=
    windowTotal pos b q i (Nat.le_trans fit ((Nat.le_div_iff_mul_le pos).mpr room)) (by omega) (fun a => a*a) rfl rfl
  have h := rawBounds qp qfit j
  dsimp only at h
  have pow : (0:Int)<A b j := (growth _).1
  have zp : (0:Int)<(b:Int)*sq (A b) j :=
    Int.mul_pos (by omega) (Int.mul_pos pow pow)
  have w := Int.mul_pos wp zp
  have lower := Int.mul_le_mul_of_nonneg_left h.1 (Int.le_of_lt wp)
  have upper := Int.mul_le_mul_of_nonneg_left h.2.1 (Int.le_of_lt wp)
  rw [Int.mul_left_comm _ 4] at lower
  rw [Int.mul_left_comm _ 3] at upper
  have p := padded (j+q) (b-1-j) (heights q b)
  change _ ≤ _*raw q b j at p
  rw [←first] at p
  have cap' : 2*(((b-1-j:Nat):Int)+(j+q:Nat))≤(W:Int) := by omega
  have scaled := Int.mul_le_mul_of_nonneg_right cap' (show (0:Int)≤raw q b j by omega)
  rw [Int.mul_assoc] at scaled
  have nn := RampEnergy.sqn (total W x)
  change 0<cov W x x ∧ _ ≤ 8*cov W x x ∧ cov W x x≤_ ∧ (j<b → cov W x x=_)
  rw [cov,second]
  change 0<_ ∧ (W:Int)*(b*sq (A b) j)≤_ ∧ _≤3*((W:Int)*(b*sq (A b) j)) ∧ _
  refine ⟨by omega,by omega,by omega,?_⟩
  intro hj
  have e : total (j+q) (heights q b)=((j+q:Nat):Int) := by
    apply ones
    intro k hk
    simp [heights,Nat.div_eq_of_lt (show k+1-q<b by omega)]
  rw [e] at first
  rw [h.2.2 hj,show total W x=(q:Int)+b-1 by omega]

theorem algebra {b q m g W a u e : Int}
    (qp : 0<q) (mp : 0<m) (wp : 0<W)
    (ap : 0<a) (pay : b*m≤q*(g*g)) (gain : q*a≤2*u)
    (upper : e≤3*(W*(b*(a*a)))) :
    e*(W*(q*(2*m)))≤24*(g*g)*((W*u)*(W*u)) := by
  have s := Int.mul_le_mul gain gain (Int.le_of_lt (Int.mul_pos qp ap)) (by
    have := Int.mul_pos qp ap; omega)
  have sqp := Int.mul_nonneg (Int.le_of_lt ap) (Int.le_of_lt ap)
  have left := Int.mul_le_mul_of_nonneg_right pay
    (Int.mul_nonneg (Int.le_of_lt qp) sqp)
  have term := Int.mul_le_mul_of_nonneg_left s (RampEnergy.sqn g)
  have eq : q*(g*g)*(q*(a*a))=g*g*(q*a*(q*a)) := by ac_rfl
  rw [eq] at left
  have z := Int.mul_le_mul_of_nonneg_left (Int.le_trans left term)
    (Int.mul_nonneg (by decide : (0:Int)≤6) (RampEnergy.sqn W))
  apply Int.le_trans (Int.mul_le_mul_of_nonneg_right upper (Int.le_of_lt
    (Int.mul_pos wp (Int.mul_pos qp (Int.mul_pos (by decide) mp)))))
  have same {u v : Int} (eq : u=v) : u≤v := by omega
  rw [show (24:Int)=6*(2*2) by decide,show (6:Int)=3*2 by decide]
  rw [show (6:Int)=3*2 by decide] at z
  exact Int.le_trans (same (by ac_rfl : 3*(W*(b*(a*a)))*(W*(q*(2*m))) =
    3*2*(W*W)*(b*m*(q*(a*a))))) (Int.le_trans z (same (by ac_rfl)))

theorem gap {P m r S q b i g : Nat} (len : P=2*m) (pos : 0<P)
    (qp : 0<q) (qfit : q≤b) (fit : b≤r) (hi : i<r*P) (room : r*P≤S) (pay : b*m≤q*(g*g)) :
    MarginZero (spaced S P q b) (wave (S+q*P) (q*P)) (S+q*P)
      (24*((g:Int)*g)) i := by
  let W := S+q*P
  let x := shift (spaced S P q b) i
  let y := wave W (q*P)
  let u := total q (fun k => heights q b (i/P+k))
  have wp : (0:Int)<W := by unfold W; omega
  have len' : q*P=2*(q*m) := by rw [len]; ac_rfl
  obtain ⟨zero,yy⟩ := pattern (W:=W) len' (by unfold W; omega)
  have covY : cov W y y=(W:Int)*(q*(2*(m:Int))) := by
    rw [cov,show total W y=0 from zero,Int.zero_mul,Int.sub_zero]
    unfold y
    rw [yy]
    simp [len]
  have xy : cov W x y=(W:Int)*(u*signed i) := by
    rw [cov,show total W y=0 from zero,Int.mul_zero,Int.sub_zero]
    exact congrArg (fun v => (W:Int)*v) (coherent len pos S q i (heights q b) (train P P (shield b)))
  have c : cov W x y*cov W x y=(W:Int)*u*(W*u) := by
    rw [xy]; unfold signed; split <;> simp [Int.mul_neg,Int.neg_mul]
  obtain ⟨ex,_,lim,_⟩ := norm len pos qp qfit fit hi room
  change 0<cov W x x*cov W y y ∧ cov W x x*cov W y y≤_* (cov W x y*cov W x y)
  rw [covY,c]
  have pay' : (b:Int)*m≤q*((g:Int)*g) := by
    simpa only [Int.natCast_mul] using (show ((b*m:Nat):Int)≤((q*(g*g):Nat):Int) by omega)
  refine ⟨Int.mul_pos ex (Int.mul_pos wp (Int.mul_pos (by omega) (by omega))),?_⟩
  exact algebra (by omega) (by omega) wp (growth (i/P/b)).1 pay'
    (gain (by omega : 0<b) qfit (i/P)) lim

#print axioms norm
#print axioms algebra
#print axioms gap
end Coherent
