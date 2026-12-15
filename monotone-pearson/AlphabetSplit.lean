import AlphabetAnchor
namespace PatternBound.Bounded
open Coherent CorrelationKernel MarginRaw BlockError Carrier PieceSigns
variable {V F L a b c d p q G : Int} {W n i j k : Nat} {x y : Seq}


variable {R A T : Int} {g : Nat}

def active (C T : Int) (x : Seq) := fun j => if T≤C*mag (x j) then x j else 0

theorem activeMass (x : Seq) (C : Int)
    (le : ∀ j, j<n → T≤C*mag (x j) → A≤mag (x j)) :
    A*mass n (active C T x)≤total n (sq x) := by
  unfold mass
  rw [←left]
  apply mono
  intro j hj
  simp only [sq,active]
  split
  · rename_i b
    have h := Int.mul_le_mul_of_nonneg_right (le j hj b) (nn (x j))
    rw [←magMul,show mag (x j*x j)=x j*x j by unfold mag; have := RampEnergy.sqn (x j); split <;> omega] at h
    exact h
  simp only [show mag 0=0 by decide,Int.mul_zero]
  exact RampEnergy.sqn _

theorem smallPart (x y : Seq) (pos : 0<T) (hi : i+W<n) :
    let C := 4*(g:Int)*tv W y
    let u := active C T x
    4*(g:Int)*mag (forward (prodAt W x y) i-forward (prodAt W u y) i)≤T := by
  intro C u
  let z := fun j => x j-u j
  have m (j) : prodAt W z y j=prodAt W x y j-prodAt W u y j := by
    unfold prodAt cov z shift
    simp only [Int.sub_mul,Carrier.sub,Int.mul_sub]
    omega
  have d : forward (prodAt W x y) i-forward (prodAt W u y) i=forward (prodAt W z y) i := by
    rw [forward,forward,forward,m,m]; omega
  rw [d]
  obtain ⟨j,hj,_,maxz⟩ := minimum (n:=n) (fun _ => True) (fun j => -mag (z j))
    ⟨0,by omega,trivial⟩
  have le := cap (i:=i) (W:=W) (b:=mag (z j)) z y (fun k hk => by
    have v := maxz k (by omega) trivial; omega)
  refine Int.le_trans (Int.mul_le_mul_of_nonneg_left le (by omega)) ?_
  rw [←Int.mul_assoc]
  change C*mag (x j-active C T x j)≤T
  unfold active
  split
  · simp only [Int.sub_self,show mag 0=0 by decide,Int.mul_zero]; omega
  rw [Int.sub_zero]; omega

theorem linearPay (lo : R*R≤(W:Int)*cov W y y) (paid : Pays W i (cov W y y) g V) :
    R*2^i≤2*(g:Int)*mag V := by
  apply squareBound (Int.mul_nonneg (by omega) (nn _))
  have t := Int.le_trans (Int.mul_le_mul_of_nonneg_right lo (RampEnergy.sqn _)) paid
  rw [show R*2^i*(R*2^i)=R*R*(2^i*2^i) by ac_rfl,
    show 2*(g:Int)*mag V*(2*g*mag V)=4*(g*g)*(mag V*mag V) by
      rw [show (4:Int)=2*2 by decide]; ac_rfl,
    ←magMul,show mag (V*V)=V*V by unfold mag; have := RampEnergy.sqn V; split <;> omega]
  exact t


theorem sumActive (x y : Seq) (s : Nat → Bool)
    (rp : 0<R) (lo : R*R≤(W:Int)*cov W y y)
    (paid : ∀ j, j<n → s j=true → Pays W i (cov W y y) g (forward (prodAt W x y) j))
    (le : ∀ j, j<n+W → R*2^i≤4*(g:Int)*tv W y*mag (x j) → A≤mag (x j)) (ap : 0≤A) :
    R*2^i*(hits s n:Int)*A≤4*(g:Int)*tv W y*total (n+W) (sq x) := by
  let C := 4*(g:Int)*tv W y
  let t := R*2^i
  let u := active C t x
  let D := forward (prodAt W u y)
  have pos : 0<t := Int.mul_pos rp (Int.pow_pos (by decide))
  have point (j) (hj : j<n) : t*one (s j)≤4*(g:Int)*mag (D j) := by
    have m := Int.mul_nonneg (show 0≤4*(g:Int) by omega) (nn (D j))
    by_cases z : s j=true
    · rw [one,if_pos z,Int.mul_one]
      let v := forward (prodAt W x y) j
      have p : t≤2*(g:Int)*mag v := linearPay lo (paid j hj z)
      have b : 4*(g:Int)*mag (v-D j)≤t := smallPart x y pos (n:=n+W) (by omega)
      have h : mag v≤mag (v-D j)+mag (D j) := by unfold mag; (repeat' split) <;> omega
      have r := Int.mul_le_mul_of_nonneg_left h (show 0≤4*(g:Int) by omega)
      rw [Int.mul_add] at r
      rw [Int.mul_assoc 2] at p
      simp only [Int.mul_assoc 4] at b r ⊢
      omega
    rw [one,if_neg z,Int.mul_zero]; exact m
  have a := mono n (fun j => t*one (s j)) (fun j => 4*(g:Int)*mag (D j)) point
  rw [left,left,←sumHits] at a
  have b := Int.mul_le_mul_of_nonneg_left (byTemplate W n u y) (show 0≤4*(g:Int) by omega)
  rw [←Int.mul_assoc] at b
  have v := Int.mul_le_mul_of_nonneg_right (Int.le_trans a b) ap
  have vp : 0≤tv W y := nonneg _ _ (fun _ _ => nn _)
  rw [Int.mul_assoc _ (mass _ u), Int.mul_comm (mass _ u)] at v
  exact Int.le_trans v (Int.mul_le_mul_of_nonneg_left (activeMass x C le)
    (Int.mul_nonneg (by omega) vp))
#print axioms sumActive


theorem atLetter (wp : 0<W) (short : n+n≤W) (u : Anchor W n x c)
    (rp : 0<R) (lo : R*R≤(W:Int)*cov W y y) (pos : hits (charged W x y g i) n≠0) :
    let C := 4*(g:Int)*tv W y
    ∃ j, j<n+W ∧ R*2^i≤C*mag (x j-c) ∧
      R*(hits (charged W x y g i) n:Int)*mag (x j-c)≤C*(208*2^i) := by
  intro C
  let z := rel x c
  let s := charged W x y g i
  have cp : 0≤C := Int.mul_nonneg (by omega) (show 0≤tv W y from nonneg _ _ (fun _ _ => nn _))
  have D (l j) : forward (prodAt W (shift z l) y) j=forward (prodAt W x y) (l+j) := by
    have e (t) : prodAt W z y t=prodAt W x y t := by
      have a := covL W 1 c (shift x t) y
      rw [Int.one_mul] at a
      rw [show affine 1 c (shift x t)=shift z t by funext k; simp [affine,shift,z,rel]] at a
      exact a
    rw [move,forward,forward,e,e]
  have ex : ∃ j, j<n+W ∧ R*2^i≤C*mag (z j) := by
    by_cases b : ∃ j, j<n+W ∧ R*2^i≤C*mag (z j)
    · exact b
    have all (j) (hj : j<n) : s j≠true := by
      intro h
      have pay := (chargedIff.mp h).2.2
      rw [←Nat.zero_add j,←D 0] at pay
      have p := linearPay lo pay
      have t : 0<R*2^i := Int.mul_pos rp (Int.pow_pos (by decide))
      have m := smallPart (W:=W) (n:=n+W) (g:=g) (i:=j) (shift z 0) y t (by omega)
      have v : forward (prodAt W (active C (R*2^i) (shift z 0)) y) j=0 := by
        let a := active C (R*2^i) (shift z 0)
        have e (k) (hk : k≤j+1) : prodAt W a y k=0 := by
          have r : total W (shift a k)=0 := by
            have eq := congrSum W (shift a k) (fun _ => 0) (by
              intro l hl
              simp only [a,shift,active,Nat.zero_add]
              exact if_neg (fun h => b ⟨k+l,by omega,h⟩))
            rw [eq,Carrier.flat,Int.mul_zero]
          unfold prodAt cov
          rw [r,Int.zero_mul,Int.sub_zero]
          have eq := congrSum W (fun l => shift a k l*y l) (fun _ => 0) (by
            intro l hl
            simp only [a,shift,active,Nat.zero_add]
            rw [if_neg (fun h => b ⟨k+l,by omega,h⟩),Int.zero_mul])
          rw [eq,Carrier.flat,Int.mul_zero,Int.mul_zero]
        rw [forward,e _ (by omega),e _ (by omega),Int.sub_self]
      dsimp only at m
      unfold C at v
      rw [v,Int.sub_zero,Int.mul_assoc 4] at m
      rw [Int.mul_assoc 2] at p; omega
    exact False.elim (pos (blank _ all))
  obtain ⟨j,hj,r,le⟩ := minimum (fun k => R*2^i≤C*mag (z k)) (fun k => mag (z k)) ex
  refine ⟨j,hj,r,?_⟩
  rcases outer s n with t|⟨l,b,e,h,v,w,eq⟩
  · exact False.elim (pos t)
  let m := b+1-l
  have len : l+m=b+1 := by unfold m; omega
  have q := u.hull wp short (i:=l) (j:=m) (by omega)
    (chargedIff.mp v).1 (by rw [len]; exact (chargedIff.mp w).2.1)
  have t := sumActive (n:=m) (shift z l) y (fun k => s (l+k)) rp lo
    (i:=i) (g:=g) (fun k _ a => by rw [D]; exact (chargedIff.mp a).2.2)
    (A:=mag (z j)) (fun k hk a => le (l+k) (by omega) a) (nn _)
  have p := Int.le_trans t (Int.mul_le_mul_of_nonneg_left q cp)
  apply Int.le_of_mul_le_mul_left _ (show 0<(2:Int)^i from Int.pow_pos (by decide))
  change 2^i*(R*(hits s n:Int)*mag (z j))≤_
  rw [eq]
  have r (x y : Int) (e : x=y) : x≤y := by omega
  exact Int.le_trans (r _ _ (by unfold m; ac_rfl)) (Int.le_trans p (r _ _ (by unfold C; ac_rfl)))
#print axioms atLetter

end PatternBound.Bounded
