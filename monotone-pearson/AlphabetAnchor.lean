import BitUpper
namespace PatternBound.Bounded
open Coherent CorrelationKernel MarginRaw BlockError Carrier PieceSigns
variable {V F L a b c d p q G : Int} {W n i j k : Nat} {x y : Seq}


variable {m : Nat}

theorem minimum (p : Nat → Prop) (v : Seq) (h : ∃ i, i<n ∧ p i) :
    ∃ i, i<n ∧ p i ∧ ∀ j, j<n → p j → v i≤v j := by
  induction n with
  | zero => obtain ⟨i,t,_⟩ := h; omega
  | succ n ih =>
    by_cases b : ∃ i, i<n ∧ p i
    · obtain ⟨i,t,a,r⟩ := ih b
      by_cases u : p n ∧ v n<v i
      · refine ⟨n,by omega,u.1,?_⟩
        intro j hj pj
        by_cases q : j=n
        · subst j; omega
        have := r j (by omega) pj; omega
      refine ⟨i,by omega,a,?_⟩
      intro j hj pj
      by_cases q : j=n
      · subst j; exact Int.le_of_not_gt (fun t => u ⟨pj,t⟩)
      exact r j (by omega) pj
    obtain ⟨i,t,a⟩ := h
    have w (j) (hj : j<n+1) (pj : p j) : j=n := by
      by_cases z : j=n
      · exact z
      exact False.elim (b ⟨j,by omega,pj⟩)
    refine ⟨i,t,a,?_⟩
    intro j hj pj
    rw [w j hj pj,w i t a]; omega

/-- Pick a common sample closest to the common mean. It also gives
a factor-two approximation to every least squares fit by a constant. -/
theorem pivotSample (x : Seq) (pos : 0<m) :
    ∃ j, j<m ∧ ∀ a b : Int, total m (sq (affine a (a*x j) x))≤
      2*total m (sq (affine a b x)) := by
  obtain ⟨j,h,_,le⟩ := minimum (fun _ => True) (sq (affine m (total m x) x))
    ⟨0,pos,trivial⟩
  have z := mono m (fun _ => sq (affine m (total m x) x) j)
    (sq (affine m (total m x) x)) (fun i t => le i t trivial)
  rw [Carrier.flat,meanMass] at z
  have mp : 0<(m:Int) := by omega
  have v := Int.le_of_mul_le_mul_left z mp
  refine ⟨j,h,?_⟩
  intro a b
  have eq (c : Int) :
      (m:Int)*total m (sq (affine a c x))=a*a*cov m x x+
         ((m:Int)*c-a*total m x)*((m:Int)*c-a*total m x) := by
    have q := covBoth m a c x
    rw [cov,show total m (affine a c x)=a*total m x-(m:Int)*c by
      unfold affine; rw [Carrier.sub,left,Carrier.flat]] at q
    have u := Int.neg_mul_neg ((m:Int)*c-a*total m x) ((m:Int)*c-a*total m x)
    rw [Int.neg_sub] at u
    unfold sq
    rw [←u]; omega
  have t := Int.mul_le_mul_of_nonneg_left v (RampEnergy.sqn a)
  have aux : (m:Int)*(a*x j)-a*total m x=a*((m:Int)*x j-total m x) := by
    rw [Int.mul_sub,Int.mul_left_comm (m:Int)]
  apply Int.le_of_mul_le_mul_left _ mp
  rw [eq,Int.mul_left_comm (m:Int) 2,eq,aux]
  have y := RampEnergy.sqn ((m:Int)*b-a*total m x)
  unfold sq affine at t
  rw [show ∀ d : Int, a*d*(a*d)=a*a*(d*d) from fun d => by ac_rfl]; omega
#print axioms pivotSample


def rel (x : Seq) (c : Int) := fun j => x j-c
def Anchor (W n : Nat) (x : Seq) (c : Int) :=
  ∀ i, i≤n → (W:Int)*total W (sq (shift (rel x c) i))≤26*varAt W x i

theorem anchor (x : Seq) (wp : 0<W) (short : n+n≤W) :
    ∃ j, j<n+W ∧ Anchor W n x (x j) := by
  let m := W-n
  obtain ⟨j,b,h⟩ := pivotSample (shift x n) (m:=m) (by unfold m; omega)
  refine ⟨n+j,by unfold m at b; omega,?_⟩
  intro i hi
  let z := shift x i
  let c := x (n+j)
  let a := (W:Int)*c
  let t := total W z
  have v := portion (W:=W) (i:=n-i) (n:=m) (affine W t z) (by unfold m; omega)
  have w : shift (affine W t z) (n-i)=affine W t (shift x n) := by
    funext k
    simp only [z,shift,affine,←Nat.add_assoc,Nat.add_sub_of_le hi]
  rw [w,show t=total W z by rfl,meanMass] at v
  have u := h W t
  change total m (sq (affine W a (shift x n)))≤_ at u
  have p := twoMeans m W a t (shift x n)
  have q := Int.mul_le_mul_of_nonneg_right
    (show (W:Int)≤m+(m:Int) by unfold m; omega) (RampEnergy.sqn (a-t))
  rw [Int.add_mul] at q
  have l := moveMean W W a t z
  change total W (sq (affine W a z))≤2*(total W (sq (affine W (total W z) z))+_) at l
  rw [meanMass] at l
  have eq : total W (sq (affine W a z))=(W:Int)*(W*total W (sq (shift (rel x c) i))) := by
    rw [←left,←left]
    apply congrSum
    intro k _
    unfold sq affine a z rel shift
    dsimp only
    rw [←Int.mul_sub]; ac_rfl
  rw [eq] at l
  apply Int.le_of_mul_le_mul_left _ (show 0<(W:Int) by omega)
  rw [Int.mul_left_comm (W:Int) 26]
  change _≤26*((W:Int)*cov W z z)
  unfold t c at *
  omega
#print axioms anchor


theorem Anchor.hull (u : Anchor W n x c) (wp : 0<W) (short : n+n≤W)
    (e : i+j≤n) (lo : varAt W x i≤4*level W k) (hi : varAt W x (i+j)≤4*level W k) :
    total (j+W) (sq (shift (rel x c) i))≤208*((2:Int)^k*2^k) := by
  have p := portion (W:=W) (i:=0) (n:=j) (shift (rel x c) i) (by omega)
  rw [show ∀ z : Seq, shift z 0=z from fun z => by funext l; simp [shift]] at p
  have m := Int.mul_le_mul_of_nonneg_left p (show 0≤(W:Int) by omega)
  have := u i (by omega)
  have := u (i+j) e
  apply Int.le_of_mul_le_mul_left _ (show 0<(W:Int) by omega)
  rw [splitSum]
  change (W:Int)*(total j (sq (shift (rel x c) i))+
    total W (sq (shift (shift (rel x c) i) j)))≤_
  rw [atShift,Int.mul_add,Int.mul_left_comm (W:Int) 208,←Int.mul_assoc (W:Int)]
  unfold level at lo hi
  omega

theorem root (p : 0<V) : ∃ r : Int, 0<r ∧ r*r≤V ∧ V≤4*(r*r) := by
  by_cases d : V=1
  · exact ⟨1,by decide,by omega,by omega⟩
  have z := minimum (n:=V.toNat+1) (fun j => V<((j:Nat):Int)*j) (fun i => i)
    ⟨V.toNat,by omega,by
      have h : (1:Int)<V := by omega
      have := Int.mul_le_mul_of_nonneg_right (show (2:Int)≤V by omega) (show 0≤V by omega)
      dsimp only; rw [show (V.toNat:Int)=V by omega]; omega⟩
  obtain ⟨i,h,b,w⟩ := z
  have t : 2≤i := by
    by_cases t : i≤1
    · rcases (show i=0 ∨ i=1 by omega) with t|t <;> subst i <;> simp at b <;> omega
    omega
  let a : Int := (i:Int)-1
  have le : a*a≤V := by
    by_cases q : V<a*a
    · have := w (i-1) (by omega) (by dsimp only; rw [show ((i-1:Nat):Int)=a by unfold a; omega]; exact q)
      dsimp only at this; omega
    omega
  have eq : (i:Int)=a+1 := by unfold a; omega
  refine ⟨a,by omega,le,?_⟩
  have s := Int.mul_le_mul (show (i:Int)≤2*a by omega) (show (i:Int)≤2*a by omega)
    (by omega) (by omega)
  rw [show 2*a*(2*a)=4*(a*a) by rw [show (4:Int)=2*2 by decide]; ac_rfl] at s
  omega

end PatternBound.Bounded
