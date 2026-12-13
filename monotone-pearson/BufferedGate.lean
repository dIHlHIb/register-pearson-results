import Buffered

/-! Uniform covariance margin at every actual window of the balanced
intersection reduction. -/
namespace Buffered
open Placed Combined PearsonGate

/-- Add an integer perturbation to the unnormalized covariance numerator. -/
def rawTest (w k : Nat) (x y : Int → Int) (noise : Int) : Prop :=
  let xs := fun i => x ((k:Int)+i)
  let idx := samples w
  passes 9999 10000 (cov idx xs xs) (cov idx y y) (cov idx xs y+noise)

def perturbedTest (w k : Nat) (x y : Int → Int) (z : Int) : Prop :=
  rawTest w k x y (z*(w:Int))

@[simp] theorem perturbedZero (w k : Nat) (x y : Int → Int) :
    perturbedTest w k x y 0 ↔ test w k x y := by simp [perturbedTest,rawTest,test]

def paddingEnergy (m d H : Nat) : Nat :=
  let V := baseline (width m (10*d))
  let X := preEnergy V m (10*d) (m*(2*d))
  filler V (E (16*(10*d))-4*H+1) X X

private theorem values {m d : Nat} (A B : Rows m d) (mp : 0<m) (hs : List Nat)
    (fit : 12*span m d+8*hs.sum≤width m d) (k : Nat) (hk : k≤span m d)
    (p : Alignments.Pair m m) (uniq : ∀ q, close d k q → q=p) :
    let W := width m d
    let V := baseline W
    let idx := samples W
    let xs := fun i => text A ((k:Int)+i)
    let y := pattern B hs
    cov idx xs xs=(W:Int)*((V:Int)+(mass A:Int)) ∧
    cov idx y y=(W:Int)*((V:Int)+((mass B+4*Packing.budget hs:Nat):Int)) ∧
    cov idx xs y=(W:Int)*((V:Int)+score (both A B p) ((k:Int)-(center d p:Int))) := by
  intro W V idx xs y
  have xx := redGood A mp k hk
  have yy := wholeGood B mp hs fit
  have xy := allCross A B mp k hk hs p uniq
  let x' := fun i => 4*i+(4*(k:Int)+1)+ext (topWave A k) i
  have eq (i : Nat) : xs i=x' i := by
    simp only [xs,x',text,ext,show ((k:Int)+(i:Int)).toNat=k+i by omega,
      windowed A k hk i,show (i:Int).toNat=i by omega]
    omega
  rw [covEq _ eq eq,covEq _ eq (fun i => rfl : ∀ i : Nat, y i=y i)]
  obtain ⟨a,b,c⟩ := pearson idx (4*(k:Int)+1) 1 (ext (topWave A k)) (ext (whole B hs))
    (asMoments xx) (asMoments yy)
  have len : idx.length=W := samples_length W
  rw [len,uniform_baseline,← Int.mul_add,asDot,xy] at a
  rw [len,uniform_baseline,← Int.mul_add,asDot,xx.2.2] at b
  rw [len,uniform_baseline,← Int.mul_add,asDot,yy.2.2] at c
  exact ⟨b,c,a⟩

theorem withPadding {m d H : Nat} (mp : 0<m) (dp : 0<d) (small : H≤d)
    (hs : List Nat) (size : 4*Packing.budget hs=paddingEnergy m d H)
    (fit : 12*span m (10*d)+8*hs.sum≤width m (10*d))
    (A B : Rows m d) (k : Nat) (hk : k≤span m (10*d)) (z : Int) (zl : -1≤z) (zh : z≤1) :
    perturbedTest (width m (10*d)) k (text (expand false A)) (pattern (expand true B) hs) z ↔
      ∃ p : Alignments.Pair m m, k=center (10*d) p ∧ OVGate.hits (both A B p)≤H := by
  let W := width m (10*d)
  let V := baseline W
  let X := preEnergy V m (10*d) (m*(2*d))
  let L := E (16*(10*d))-4*H
  let e := paddingEnergy m d H
  let c := V+L-3
  have wp : 0<(W:Int) := by dsimp [W,width]; omega
  have lp : 4≤L := by
    have := Packing.coin_formula (16*(10*d))
    have := Nat.le_pow (a:=16*(10*d)) (by decide : 0<3)
    unfold L E
    omega
  have cval : (c:Int)=(V:Int)+(L:Int)-3 := by
    unfold c
    rw [Int.ofNat_sub (by omega)]
    simp
  obtain ⟨p,uniq⟩ := pick (d:=10*d) mp (by omega) k
  let bits := both (expand false A) (expand true B) p
  let lag := (k:Int)-(center (10*d) p:Int)
  let s := score bits lag
  have len : bits.length=10*d := bothLen _ _ _
  have cls := threshold_classify bits lag H (by omega)
  dsimp only at cls
  rw [len] at cls
  change (s≤(L:Int)-4 ∨ (L:Int)≤s) ∧ ((L:Int)≤s ↔ lag=0 ∧ OVGate.hits bits≤H) at cls
  obtain ⟨_,low,high⟩ := data m d H mp dp small
  change 10000^2*c^2≤9999^2*X*(X+e) at low
  change 9999^2*X*(X+e)<10000^2*(c+2)^2 at high
  have lo := Int.ofNat_le.mpr low
  have hi := Int.ofNat_lt.mpr high
  simp only [Nat.pow_two,Int.natCast_mul,Int.natCast_add,Int.cast_ofNat_Int,Int.mul_assoc] at lo hi
  have gate := PearsonGate.gate 9999 10000 (X:Int) ((X+e:Nat):Int) (c:Int) 2
    ((V:Int)+s+z) (by decide)
    (by simp only [Int.natCast_add]; omega) (by simp only [Int.natCast_add]; omega)
    (by rcases cls.1 with h|h <;> omega)
  have decision : passes 9999 10000 (X:Int) ((X+e:Nat):Int) ((V:Int)+s+z) ↔
      lag=0 ∧ OVGate.hits bits≤H := by
    rw [gate,← cls.2]
    rcases cls.1 with low|high <;> omega
  obtain ⟨xx,yy,xy⟩ := values (expand false A) (expand true B) mp hs fit k hk p uniq
  have xm : V+mass (expand false A)=X := by
    simp [X,preEnergy,mass,balancedOnes,Nat.add_assoc]
  have ym : V+(mass (expand true B)+4*Packing.budget hs)=X+e := by
    simp [X,preEnergy,mass,balancedOnes,size,e,Nat.add_assoc]
  change _ = (W:Int)*((V:Int)+(mass (expand false A):Int)) at xx
  change _ = (W:Int)*((V:Int)+((mass (expand true B)+4*Packing.budget hs:Nat):Int)) at yy
  change _ = (W:Int)*((V:Int)+s) at xy
  rw [← Int.natCast_add,xm] at xx
  rw [← Int.natCast_add,ym] at yy
  unfold perturbedTest rawTest
  dsimp only
  rw [xx,yy,xy,Int.mul_comm z,← Int.mul_add,scale (hw:=wp),decision]
  change (lag=0 ∧ OVGate.hits (both (expand false A) (expand true B) p)≤H) ↔ _
  rw [balancedHits]
  unfold lag
  constructor
  · rintro ⟨eqk,h⟩
    exact ⟨p,by omega,h⟩
  · rintro ⟨q,eqk,h⟩
    have eqp := uniq q (nearAt _ _ q eqk)
    subst q
    exact ⟨by omega,h⟩

theorem allWindows (m d H : Nat) (mp : 0<m) (dp : 0<d) (small : H≤d) :
    ∃ hs : List Nat, Packing.Greedy hs ∧ 4*Packing.budget hs=paddingEnergy m d H ∧
      12*span m (10*d)+8*hs.sum≤width m (10*d) ∧ hs.length≤(width m (10*d)).log2+21856 ∧
      ∀ (A B : Rows m d) (k : Nat), k≤span m (10*d) → ∀ z : Int, -1≤z → z≤1 →
        (perturbedTest (width m (10*d)) k (text (expand false A)) (pattern (expand true B) hs) z ↔
         ∃ p : Alignments.Pair m m, k=center (10*d) p ∧ OVGate.hits (both A B p)≤H) := by
  obtain ⟨⟨hs,greedy,cost,fit,count⟩,_,_⟩ := data m d H mp dp small
  exact ⟨hs,greedy,cost,fit,count,withPadding mp dp small hs cost fit⟩

private theorem rawMono (w k : Nat) (x y : Int → Int) {a b : Int}
    (le : a≤b) (yes : rawTest w k x y a) : rawTest w k x y b := by
  let v := cov (samples w) (fun i => x ((k:Int)+i)) y
  let X := cov (samples w) (fun i => x ((k:Int)+i)) (fun i => x ((k:Int)+i))
  let Y := cov (samples w) y y
  change 0<v+a ∧ (9999*9999)*(X*Y)<(10000*10000)*((v+a)*(v+a)) at yes
  change 0<v+b ∧ (9999*9999)*(X*Y)<(10000*10000)*((v+b)*(v+b))
  have ab : v+a≤v+b := by omega
  have h₁ := Int.mul_le_mul_of_nonneg_left ab (show 0≤v+a by omega)
  have h₂ := Int.mul_le_mul_of_nonneg_right ab (show 0≤v+b by omega)
  have h₃ := Int.mul_le_mul_of_nonneg_left (Int.le_trans h₁ h₂)
    (show (0:Int)≤10000*10000 by decide)
  exact ⟨by omega,Int.lt_of_lt_of_le yes.2 h₃⟩

/-- Includes every integer between the two extreme perturbations of the
raw covariance numerator, at unit resolution in that numerator. -/
theorem rawWithPadding {m d H : Nat} (mp : 0<m) (dp : 0<d) (small : H≤d)
    (hs : List Nat) (size : 4*Packing.budget hs=paddingEnergy m d H)
    (fit : 12*span m (10*d)+8*hs.sum≤width m (10*d))
    (A B : Rows m d) (k : Nat) (hk : k≤span m (10*d)) (noise : Int)
    (lo : -(width m (10*d):Int)≤noise) (hi : noise≤(width m (10*d):Int)) :
    rawTest (width m (10*d)) k (text (expand false A)) (pattern (expand true B) hs) noise ↔
      ∃ p : Alignments.Pair m m, k=center (10*d) p ∧ OVGate.hits (both A B p)≤H := by
  have low := withPadding mp dp small hs size fit A B k hk (-1) (by decide) (by decide)
  have high := withPadding mp dp small hs size fit A B k hk 1 (by decide) (by decide)
  simp only [perturbedTest,Int.neg_mul,Int.one_mul] at low high
  exact ⟨fun yes => high.mp (rawMono _ _ _ _ hi yes),
    fun hit => rawMono _ _ _ _ lo (low.mpr hit)⟩

#print axioms perturbedZero
#print axioms withPadding
#print axioms allWindows
#print axioms rawWithPadding
end Buffered
