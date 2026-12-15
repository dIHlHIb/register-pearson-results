import AsymmetricUpper
namespace PatternBound.Bounded
open Coherent CorrelationKernel MarginRaw BlockError Carrier PieceSigns
variable {V F L a b c d p q G : Int} {W n i j k : Nat} {x y : Seq}


def mass (n : Nat) (x : Seq) := total n (fun j => mag (x j))

theorem magSum (n : Nat) (x : Seq) : mag (total n x)≤mass n x := by
  induction n with
  | zero => simp [total,mass,mag]
  | succ n ih =>
    unfold mass at *
    rw [total,total]
    unfold mag at *
    (repeat' split) <;> omega

theorem magMul (a b : Int) : mag (a*b)=mag a*mag b := by
  have eq (a : Int) : mag a=(a.natAbs:Int) := by unfold mag; split <;> omega
  rw [eq,eq,eq,Int.natAbs_mul,Int.natCast_mul]

theorem magSq (a : Int) : mag a≤a*a := by
  by_cases z : a=0
  · simp [z,mag]
  have h := Int.mul_le_mul_of_nonneg_left (show 1≤mag a by unfold mag; split <;> omega) (nn a)
  rw [←magMul,Int.mul_one,show mag (a*a)=a*a by unfold mag; have := RampEnergy.sqn a; split <;> omega] at h
  exact h

/-- The integer lattice permits an L1 estimate with a fractional center.
The comparison sample v need not belong to the reference window. -/
theorem pivot (W : Nat) (x : Seq) (v : Int) :
    let u := (W:Int)*v-total W x
    (W:Int)*mag u≤u*u+cov W x x := by
  intro u
  have m := magSum W (fun j => v-x j)
  rw [Carrier.sub,Carrier.flat] at m
  have s := mono W (fun j => mag (v-x j)) (fun j => (v-x j)*(v-x j)) (fun i _ => magSq _)
  have r := Int.mul_le_mul_of_nonneg_left (Int.le_trans m s) (show 0≤(W:Int) by omega)
  refine Int.le_trans r ?_
  have eq : (fun j => (v-x j)*(v-x j)) =
      (fun j => v*v-2*(v*x j)+x j*x j) := by
    funext j
    rw [Int.sub_mul,Int.mul_sub,Int.mul_sub,Int.mul_comm (x j) v]; omega
  unfold u
  rw [eq,Carrier.add,Carrier.sub,Carrier.flat,left,left,cov]
  simp only [Int.sub_mul,Int.mul_sub,Int.mul_add,Int.mul_assoc,
    Int.mul_left_comm (W:Int) 2,Int.mul_left_comm (total W x) (W:Int),
    Int.mul_comm (total W x) v,Int.mul_left_comm v (W:Int)]
  omega

theorem l1 (W n : Nat) (x : Seq) :
    (W:Int)*mass n (affine W (total W x) x)≤
      total n (sq (affine W (total W x) x))+(n:Int)*cov W x x := by
  unfold mass
  rw [←left,←Carrier.flat n (cov W x x),←Carrier.add]
  exact mono _ _ _ (fun _ _ => pivot _ _ _)

theorem templateMass (wp : 0<W) (y : Seq) :
    mass W (center W y)≤2*cov W y y := by
  have e := l1 W W y
  rw [meanMass] at e
  have eq : mass W (center W y)=mass W (affine W (total W y) y) := by
    apply congrSum
    intro i hi
    rw [center,if_pos hi,affine]
  rw [eq]
  apply Int.le_of_mul_le_mul_left _ (show 0<(W:Int) by omega)
  rw [Int.mul_left_comm (W:Int) 2]; omega
#print axioms templateMass


theorem hullMass (x : Seq) (wp : 0<W) (short : n+n≤W) (lp : 0≤L)
    (lo : varAt W x 0≤4*L) (hi : varAt W x n≤4*L) :
    mass (n+W) (affine W (total W x) x)≤88*L := by
  have f := centerBudget x short lo hi
  have r := l1 W (n+W) x
  have e : shift x 0=x := by funext i; simp [shift]
  rw [varAt,e] at lo
  have t := Int.mul_le_mul_of_nonneg_left lo (show 0≤((n+W:Nat):Int) by omega)
  have u := Int.mul_le_mul_of_nonneg_right (show ((n+W:Nat):Int)≤2*W by omega)
    (show 0≤4*L by omega)
  rw [show (2:Int)*W*(4*L)=8*((W:Int)*L) by rw [show (8:Int)=2*4 by decide]; ac_rfl] at u
  apply Int.le_of_mul_le_mul_left _ (show 0<(W:Int) by omega)
  rw [Int.mul_left_comm (W:Int) 88]; omega

theorem massPart (x : Seq) (len : i+n≤W) : mass n (shift x i)≤mass W x := by
  have nn0 (x : Seq) (n) : 0≤mass n x := nonneg _ _ (fun _ _ => nn _)
  have a := nn0 x i
  have b := nn0 (shift x (i+n)) (W-(i+n))
  have eq := splitSum (i+n) (W-(i+n)) (fun j => mag (x j))
  rw [Nat.add_sub_of_le len,splitSum] at eq
  change mass W x=mass i x+mass n (shift x i)+mass (W-(i+n)) (shift x (i+n)) at eq
  omega

theorem linear (m n : Nat) (coef z : Seq) (f : Seq)
    (identity : ∀ i, f i=total m (fun j => coef j*z (i+j))) :
    mass n f≤mass m coef*mass (n+m-1) z := by
  have bound (j) (hj : j<m) :
      total n (fun i => mag (coef j*z (i+j)))≤mag (coef j)*mass (n+m-1) z := by
    simp only [magMul,left]
    apply Int.mul_le_mul_of_nonneg_left _ (nn _)
    have := massPart (i:=j) (n:=n) (W:=n+m-1) z (by omega)
    unfold mass shift at this
    simpa only [Nat.add_comm j] using this
  have b := mono n (fun i => mag (f i))
    (fun i => total m fun j => mag (coef j*z (i+j)))
    (fun i _ => by dsimp only; rw [identity]; exact magSum _ _)
  rw [swap] at b
  exact Int.le_trans b (by unfold mass; rw [←factor]; exact mono _ _ _ bound)

theorem byTemplate (W n : Nat) (x y : Seq) :
    mass n (forward (prodAt W x y))≤tv W y*mass (n+W) x := by
  have r := linear (W+1) n (kernel W y) x (forward (prodAt W x y))
    (fun i => (difference W i x y).symm)
  rw [show n+(W+1)-1=n+W by omega] at r
  exact r

theorem byText (W n : Nat) (x y : Seq) (wp : 0<W) :
    mass n (forward (prodAt W x y))≤(2*cov W y y)*mass (n+W-1) (forward x) := by
  refine Int.le_trans (linear W n (center W y) (forward x) _ ?_) ?_
  · intro i
    unfold forward
    simp only [Int.mul_sub,Carrier.sub,show ∀ j, i+j+1=i+1+j from fun j => by omega,dot]
  apply Int.mul_le_mul_of_nonneg_right (templateMass wp y)
  exact nonneg _ _ (fun _ _ => nn _)

#print axioms hullMass
#print axioms byTemplate
#print axioms byText


/-- Low energy envelope for the total absolute change of the scaled
covariance. The input range does not enter this estimate. -/
theorem lowScale (x y : Seq) (wp : 0<W) (short : n+n≤W) (lp : 0≤L)
    (lo : varAt W x 0≤4*L) (hi : varAt W x n≤4*L) :
    (W:Int)*mass n (forward (prodAt W x y))≤tv W y*(88*L) := by
  let z := affine W (total W x) x
  have eq : mass n (forward (prodAt W z y))=(W:Int)*mass n (forward (prodAt W x y)) := by
    unfold mass
    rw [←left]
    apply congrSum
    intro j _
    have m (i) : prodAt W z y i=(W:Int)*prodAt W x y i :=
      covL W _ _ (shift x i) y
    rw [forward,forward,m,m,←Int.mul_sub,magMul,
      show mag W=W by unfold mag; split <;> omega]
  rw [←eq]
  exact Int.le_trans (byTemplate W n z y)
    (Int.mul_le_mul_of_nonneg_left (hullMass x wp short lp lo hi)
      (nonneg _ _ (fun _ _ => nn _)))

theorem cap (x y : Seq) (range : ∀ j, j≤i+W → mag (x j)≤b) :
    mag (forward (prodAt W x y) i)≤tv W y*b := by
  rw [forward,←difference]
  apply Int.le_trans (magSum _ _)
  unfold mass tv
  rw [←factor]
  apply mono
  intro j hj
  dsimp only
  rw [magMul]
  exact Int.mul_le_mul_of_nonneg_left (range _ (by omega)) (nn _)
#print axioms lowScale
#print axioms cap

end PatternBound.Bounded
