import AlphabetUpper
namespace BinaryPearson
open Coherent CorrelationKernel MarginRaw BlockError Carrier PieceSigns PatternBound PatternBound.Bounded
variable {r s W g J a m q i j n k P L d T b : Nat} {U A B : Int} {x y : Seq}


def pull (y : Seq) (j i : Nat) := if i≤j then y (j-i) else 0

theorem prefixEnergy (W n : Nat) (y : Seq) (zero : ∀ j, W≤j → y j=0) :
    total n (sq y)≤total W (sq y) := by
  by_cases t : n≤W
  · have h := portion (n:=n) (i:=0) (W:=W) y (by omega)
    rwa [show shift y 0=y by funext j; simp [shift]] at h
  conv => lhs; rw [←Nat.add_sub_of_le (show W≤n by omega),splitSum]
  have e : total (n-W) (fun j => sq y (W+j))=0 := by
    apply emptySum
    intro j _
    rw [sq,zero _ (by omega),Int.zero_mul]
  rw [e,Int.add_zero]; omega

theorem pullSq (W n j : Nat) (y : Seq) :
    total n (sq (pull (center W y) j))≤(W:Int)*cov W y y := by
  let z := center W y
  have lim : total n (sq (pull z j))≤total (j+1) (sq (pull z j)) :=
    prefixEnergy _ _ _ (fun k h => by simp [pull,show ¬ k≤j by omega])
  apply Int.le_trans lim
  have eq : total (j+1) (sq (pull z j))=total (j+1) (sq z) := by
    rw [mirror (j+1) (sq z)]
    apply congrSum
    intro k hk
    simp [sq,pull,show k≤j by omega]
  rw [eq,←centeredMass]
  exact prefixEnergy _ _ _ (fun k h => by simp [z,center,Nat.not_lt.mpr h])

theorem expanded (x y : Seq) (le : i≤n) :
    total (n+W) (fun j => x j*pull (center W y) j i)=prodAt W x y i := by
  let f := fun j => x j*pull (center W y) j i
  have e := splitSum i (W+(n-i)) f
  rw [show i+(W+(n-i))=n+W by omega,splitSum W] at e
  have l : total i f=0 := by
    apply emptySum; intro j hj; simp [f,pull,show ¬ i≤j by omega]
  have r : total (n-i) (fun k => f (i+(W+k)))=0 := by
    apply emptySum
    intro k _
    simp [f,pull,center,show i≤i+(W+k) by omega,show i+(W+k)-i=W+k by omega,show ¬W+k<W by omega]
  rw [l,r,Int.zero_add,Int.add_zero] at e
  rw [e,←PatternBound.dot]
  apply congrSum
  intro k _
  simp [f,pull,Int.mul_comm,show i+k-i=k by omega]

theorem reverseYoung (n W : Nat) (x y : Seq) :
    total (n+1) (sq (prodAt W x y))≤mass (n+W) x*mass (n+W) x*((W:Int)*cov W y y) := by
  let f := fun i j => x j*pull (center W y) j i
  have e : total (n+1) (sq (prodAt W x y))=
      total (n+1) (fun i => total (n+W) (f i)*total (n+W) (f i)) :=
    congrSum _ _ _ (fun i hi => by dsimp [sq,f]; rw [expanded x y (by omega)])
  rw [e]
  apply bilinear (n+1) (n+W) f f
  intro j _ k _
  exact crossSum _ _ _ _ _ (pullSq _ _ j y) (pullSq _ _ k y)
#print axioms reverseYoung


/-- All starts on a short span with large absolute correlation at
one variance level. No compression hypothesis on either input. -/
theorem popular (wp : 0<W) (yp : 0<cov W y y) (short : n+n≤W)
    (s : Nat → Bool) (mark : ∀ j, j<n+1 → s j=true →
      varAt W x j≤4*level W i ∧ Pays W i (cov W y y) g (prodAt W x y j)) :
    hits s (n+1)≤173056*(g*g)*(2^i*2^i) := by
  rcases outer s (n+1) with b|⟨l,r,h,v,a,b,e⟩
  · rw [b]; omega
  obtain ⟨c,_,p⟩ := anchor x wp short
  let u := r-l
  have len : l+u=r := by unfold u; omega
  let z := shift (rel x (x c)) l
  let t := fun k => s (l+k)
  let M := (W:Int)*cov W y y
  let T := (2:Int)^i
  have tp : 0<T := Int.pow_pos (by decide)
  have mp : 0<M := Int.mul_pos (by omega) yp
  have d := p.hull wp short (i:=l) (j:=u) (k:=i)
    (by omega) (mark l (by omega) a).1 (by rw [len]; exact (mark r v b).1)
  have massCap : mass (u+W) z≤208*(T*T) :=
    Int.le_trans (mono _ _ _ (fun _ _ => magSq _)) d
  have sqCap := Int.mul_self_le_mul_self
    (show 0≤mass (u+W) z from nonneg _ _ (fun _ _ => nn _)) massCap
  have up := Int.le_trans (reverseYoung u W z y)
    (Int.mul_le_mul_of_nonneg_right sqCap (Int.le_of_lt mp))
  let P := prodAt W z y
  have gp : 0≤4*((g:Int)*g) := Int.mul_nonneg (by decide) (RampEnergy.sqn _)
  have point (k) (hk : k<u+1) : M*(T*T)*one (t k)≤4*((g:Int)*g)*sq P k := by
    by_cases w : t k=true
    · rw [one,if_pos w,Int.mul_one]
      have q := (mark (l+k) (by omega) w).2
      have zEq : P k=prodAt W x y (l+k) := by
        have w := covL W 1 (x c) (shift x (l+k)) y
        rw [Int.one_mul,show affine 1 (x c) (shift x (l+k))=shift z k by
          unfold z; rw [atShift]; funext j; simp [affine,rel,shift]] at w
        exact w
      rw [sq,zEq]; exact q
    rw [one,if_neg w,Int.mul_zero]
    exact Int.mul_nonneg gp (RampEnergy.sqn _)
  have r₁ := mono (u+1) (fun k => M*(T*T)*one (t k))
    (fun k => 4*((g:Int)*g)*sq P k) point
  rw [left,left,←sumHits] at r₁
  have r₂ := Int.le_trans r₁ (Int.mul_le_mul_of_nonneg_left up gp)
  rw [e,show r+1-l=u+1 by omega]
  apply Int.ofNat_le.mp
  simp only [Int.natCast_mul,Int.natCast_pow,show ((2:Nat):Int)=2 by decide,
    show ((173056:Nat):Int)=4*208*208 by decide]
  apply Int.le_of_mul_le_mul_left _ (Int.mul_pos mp (Int.mul_pos tp tp))
  have aux (x y : Int) (e : x=y) : x≤y := by omega
  refine Int.le_trans r₂ (aux _ _ ?_)
  unfold T M
  ac_rfl
#print axioms popular

end BinaryPearson
