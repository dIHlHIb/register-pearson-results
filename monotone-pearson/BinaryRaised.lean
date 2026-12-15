import BinaryInsert
namespace BinaryPearson
open Coherent CorrelationKernel MarginRaw BlockError Carrier PieceSigns PatternBound PatternBound.Bounded
variable {r s W g J a m q i j n k P L d T b : Nat} {U A B : Int} {x y : Seq}

open Pulses
variable {X S pad H p u v R : Nat}

def raised (S pad X P H : Nat) (U : Int) :=
  insertOnes (stream S pad X P U) (S+pad+S) H

def raisedVar (W P X T H : Nat) (U : Int) :=
  ((W+H:Nat):Int)*(T*(U*U+((P-X:Nat):Int))+H)-
    (sumX P X T U+H)*(sumX P X T U+H)

def raisedCross (W P X L T q H : Nat) (U A B z : Int) :=
  A*(((W+H:Nat):Int)*(sumX P X L U+H)-(sumX P X T U+H)*((L*P+H:Nat):Int))+
    B*(((W+H:Nat):Int)*(q*U*z))

theorem Layout.raisedLaw (h : Layout W P X a L T pad q) (room : a+q≤L)
    (U A B : Int) (H : Nat) (hi : i<a*P) :
    let x := raised (a*P) pad X P H U
    let y := mix (W+H) (L*P+H) (q*P) A B
    cov (W+H) (shift x i) (shift x i)=raisedVar W P X T H U ∧
    cov (W+H) y y=mixNorm (W+H) (L*P+H) (q*P) A B ∧
    cov (W+H) (shift x i) y=raisedCross W P X L T q H U A B (signed i) := by
  intro x y
  have wd := h.width
  rw [h.span,Nat.add_mul] at wd
  have fit : a*P≤T*P := by rw [h.span,Nat.add_mul]; omega
  have even (k : Nat) : k*P%2=0 := by rw [Nat.mul_mod,h.even]; simp
  have space := Nat.mul_le_mul_right P room
  rw [Nat.add_mul] at space
  let u := stream (a*P) pad X P U
  let p := a*P+pad+a*P
  have start : i≤p := by unfold p; omega
  have finish : p≤i+W := by unfold p; omega
  have raw (f : Int → Int) (z : f 0=0) :
      total (W+H) (fun k => f (shift x i k)) =
        (T:Int)*(f U+((P-X:Nat):Int)*f 1)+(H:Int)*f 1 := by
    have b := moment (U:=U) (pad:=pad) (Nat.le_of_lt hi) fit h.pos h.limit f z
    rw [←h.width] at b
    exact (inserted u f H start finish).trans (by rw [b])
  have m : total (W+H) (shift x i)=sumX P X T U+H := by
    have z := raw id rfl
    simp only [id,Int.mul_one] at z; exact z
  have sqr := raw (fun v => v*v) (by decide)
  simp only [Int.mul_one] at sqr
  have size : L*P+H≤W+H := by omega
  refine ⟨by rw [cov,sqr,m]; rfl,norm A B size (by omega) (even q),?_⟩
  have r : BinaryPearson.dot (W+H) (shift x i) (tail (W+H) (L*P+H)) =
      sumX P X L U+H := by
    apply (tailInsert u H (show L*P≤W by omega) (by unfold p; omega) finish).trans
    rw [tailDot (b:=a*P+pad) (by omega) (by omega) h.pos h.limit i]; rfl
  let b := W-q*P
  have s : W=b+q*P := by unfold b; omega
  have z := even a
  have z := even L
  have z := even q
  have t : BinaryPearson.dot (W+H) (shift x i) (wave (W+H) (q*P)) =
      (q:Int)*U*signed i := by
    apply (waveInsert u H (show q*P≤W by omega) (show p≤i+(W-q*P) by unfold p; omega)).trans
    exact spinDot (S:=a*P) (pad:=pad) s (by omega) h.pos h.limit h.plateau h.even (by omega) i
  have zero := (Pulses.pattern (show q*P=2*(q*P/2) by omega) (W:=W+H) (by omega)).1
  unfold BinaryPearson.dot at r t
  unfold y
  rw [linearRight,cov,cov,r,t,m,tailSum size,zero,Int.mul_zero,Int.sub_zero]
  rfl

#print axioms Layout.raisedLaw
theorem Layout.raisedCertificate (h : Layout W P X a L T pad q) (room : a+q≤L) (H : Nat) (U A B p t : Int) (G : Nat)
    (guard : ∀ z, z=1 ∨ z= -1 →
      let E := raisedVar W P X T H U*mixNorm (W+H) (L*P+H) (q*P) A B
      let C := 6*raisedCross W P X L T q H U A B z
      MarginGap.Gap G p t E C ∧ (MarginGap.test p t E C=true ↔ z=1)) :
    let x := raised (a*P) pad X P H U
    let y := mix (W+H) (L*P+H) (q*P) A B
    let n := a*P-1
    n≤W+H ∧ Pieces x (W+H+n) (6*(T+a)+2+2) ∧ Pieces y (W+H) (q*P+1) ∧
      separated x y (W+H) n G p t ∧ outputs x y (W+H) n p t=a*P/2 ∧
      ∀ i, i≤n → varAt (W+H) x i=raisedVar W P X T H U := by
  intro x y n
  have pp := Nat.lt_of_lt_of_le h.pos h.limit
  have ap := Nat.mul_pos h.runs pp
  have fit : a*P≤T*P := by rw [h.span,Nat.add_mul]; omega
  have wd := h.width
  have active (i) (hi : i≤n) :
      MarginGap.Gap G p t (energy x y (W+H) i) (6*cov (W+H) (shift x i) y) ∧
      (accepted x y (W+H) p t i=true ↔ i%2=0) := by
    obtain ⟨u,v,w⟩ := h.raisedLaw room U A B H (i:=i) (by unfold n at hi; omega)
    unfold accepted energy x y
    rw [u,v,w]
    have z := guard (signed i) (by unfold signed; split <;> simp)
    have e : signed i=1 ↔ i%2=0 := by unfold signed; split <;> omega
    exact ⟨z.1,z.2.trans e⟩
  refine ⟨by unfold n; omega,?_,mixCuts _ _,fun i hi => (active i hi).1,?_,
    fun i hi => (h.raisedLaw room U A B H (i:=i) (by unfold n at hi; omega)).1⟩
  · have c := Nat.mul_le_mul_right P room
    rw [Nat.add_mul] at c
    have e := h.span
    have t0 : a*P+pad+a*P≤W+n := by rw [h.width,e,Nat.add_mul]; omega
    rw [show W+H+n=W+n+H by omega]
    apply insertedCuts _ _ _ t0
    rw [show W+n=(T+a)*P+pad-1 by rw [Nat.add_mul]; unfold n; omega]
    exact gapCuts pp (by rw [Nat.add_mul]; omega) pad X U (fun _ => 1)
  have test (i) (hi : i≤n) := (active i hi).2
  have v := Pulses.alternating n _ test
  have z := runCount n (accepted x y (W+H) p t)
  have first := test 0 (by omega)
  have last := test n (by omega)
  have even : a*P%2=0 := by rw [Nat.mul_mod,h.even]; simp
  unfold outputs
  unfold n at *
  split at z <;> split at z <;> omega
#print axioms Layout.raisedCertificate


end BinaryPearson
