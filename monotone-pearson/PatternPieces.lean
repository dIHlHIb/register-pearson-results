import NormLayers
namespace PatternBound
open Coherent CorrelationKernel MarginRaw BlockError Carrier PieceSigns
variable {V F L a b c d p q G : Int} {W n i j k : Nat} {x y : Seq}


def walk (f : Seq) (n : Nat) := total n (fun i => mag (f i-f (i+1)))
def lengthTV (f : Seq) (n : Nat) := mag (f 0)+walk f n+mag (f n)
def ordered (f : Seq) (n : Nat) :=
  (∀ i, i<n → f i≤f (i+1)) ∨ (∀ i, i<n → f (i+1)≤f i)

/-- The second index counts samples. Pieces need only be monotone internally. -/
inductive Parts : Seq → Nat → Nat → Prop where
  | single (f : Seq) (m : Nat) (h : ordered f m) : Parts f (m+1) 1
  | join {f : Seq} {n m s : Nat} (head : ordered f m)
      (tail : Parts (shift f (m+1)) (n+1) s) : Parts f (m+1+(n+1)) (s+1)

theorem present (n : Nat) (y : Seq) :
    tv (n+1) y=lengthTV (center (n+1) y) n := by
  let f := center (n+1) y
  have beg : total (n+1) (fun j => mag (kernel (n+1) y j))=mag (f 0)+walk f n := by
    rw [Nat.add_comm n 1,splitSum,Nat.add_comm 1 n]
    have eq : total 1 (fun j => mag (kernel (n+1) y j))=mag (f 0) := by
      rw [total,total,Int.zero_add]
      change mag (lag f 0-f 0)=_
      simp only [lag,if_pos,Int.zero_sub]
      unfold mag; split <;> split <;> omega
    rw [eq]
    congr 1
    unfold walk
    apply congrSum
    intro i _
    change mag (lag f (1+i)-f (1+i))=_
    rw [lag,if_neg (by omega),show 1+i-1=i by omega,Nat.add_comm 1]
  have endpt : center (n+1) y (n+1)=0 := by simp [center]
  rw [tv,total,beg,lengthTV]
  change _+mag (lag f (n+1)-center (n+1) y (n+1))=_
  rw [endpt,Int.sub_zero,lag,if_neg (by omega),Nat.add_sub_cancel]

theorem walkMono (h : ordered x n) : walk x n=mag (x 0-x n) := by
  induction n with
  | zero => simp [walk,total,mag]
  | succ n ih =>
    have p : ordered x n := by
      rcases h with h|h
      · exact .inl (fun i hi => h i (by omega))
      exact .inr (fun i hi => h i (by omega))
    change walk x n+mag (x n-x (n+1))=_
    rw [ih p]
    rcases h with h|h
    · have lo : x 0≤x n := by
        clear ih p
        induction n with
        | zero => exact Int.le_refl _
        | succ n ih =>
          exact Int.le_trans (ih (fun i hi => h i (by omega))) (h n (by omega))
      have := h n (by omega)
      unfold mag; split <;> split <;> split <;> omega
    have hi : x n≤x 0 := by
      clear ih p
      induction n with
      | zero => exact Int.le_refl _
      | succ n ih =>
        exact Int.le_trans (h n (by omega)) (ih (fun i hi => h i (by omega)))
    have := h n (by omega)
    unfold mag; split <;> split <;> split <;> omega

theorem combineWalk (x : Seq) (m n : Nat) :
    lengthTV x (m+1+n)≤lengthTV x m+lengthTV (shift x (m+1)) n := by
  have edge : mag (x m-x (m+1))≤mag (x m)+mag (x (m+1)) := by
    unfold mag; split <;> split <;> split <;> omega
  have e : walk x (m+1+n)=walk x m+mag (x m-x (m+1))+walk (shift x (m+1)) n := by
    unfold walk; rw [splitSum,total]
    simp only [shift,Nat.add_assoc]
  unfold lengthTV
  rw [e]
  simp only [shift,Nat.add_zero]
  omega


theorem walkCost (z : Seq) (n : Nat) (h : ordered z n) :
    lengthTV z n*lengthTV z n≤16*total (n+1) (sq z) := by
  have a := portion (i:=0) (W:=n+1) (n:=1) z (by omega)
  have b := portion (i:=n) (W:=n+1) (n:=1) z (by omega)
  have eq (i : Nat) : total 1 (sq (shift z i))=z i*z i := by simp [total,sq,shift]
  rw [eq] at a b
  have w := walkMono h
  have p : lengthTV z n=2*z 0 ∨ lengthTV z n= -2*z 0 ∨
      lengthTV z n=2*z n ∨ lengthTV z n= -2*z n ∨
      lengthTV z n=2*(z 0-z n) ∨ lengthTV z n=2*(z n-z 0) := by
    rw [lengthTV,w]
    unfold mag; split <;> split <;> split <;> omega
  have d := dif (z 0) (z n)
  have e := dif (z n) (z 0)
  have pos := energyPos (n+1) z
  rcases p with p|p|p|p|p|p <;> rw [p] <;>
    simp only [Int.mul_zero,Int.zero_add,Int.neg_mul,Int.neg_mul_neg,Int.mul_neg,Int.neg_neg,
      Int.mul_assoc,Int.mul_left_comm _ (2:Int)] <;> omega

theorem squareBound (nn : 0≤b) (h : a*a≤b*b) : a≤b := by
  apply Int.le_of_not_gt
  intro lt
  have u := Int.mul_lt_mul_of_pos_left lt (show 0<a by omega)
  have v := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt lt) nn
  omega

private theorem joinCost {e f : Int} (z : 0≤c) (u : c≤a+b) (d0 : 0≤d)
    (ep : 0≤e) (fp : 0≤f) (l : a*a≤16*e) (r : b*b≤d*(16*f)) :
    c*c≤(d+1)*(16*(e+f)) := by
  have w : 2*(a*b)≤d*(16*e)+16*f := by
    have v := Int.mul_nonneg d0 (show 0≤16*e by omega)
    apply squareBound (by omega)
    have p := Int.mul_le_mul l r (RampEnergy.sqn _) (by omega)
    rw [show a*a*(b*b)=(a*b)*(a*b) by ac_rfl,
      show 16*e*(d*(16*f))=d*(16*e)*(16*f) by ac_rfl] at p
    have q := RampEnergy.sqn (d*(16*e)-16*f)
    rw [show 2*(a*b)*(2*(a*b))=2*(2*(a*b*(a*b))) by ac_rfl]
    generalize d*(16*e)=x at p q ⊢
    generalize 16*f=y at p q ⊢
    simp only [Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,Int.mul_comm y x] at q ⊢
    omega
  have v := Int.mul_le_mul u u z (by omega)
  rw [Int.add_mul,Int.mul_add,Int.mul_add,Int.mul_comm b a] at v
  rw [Int.add_mul,Int.one_mul,Int.mul_add (16:Int),Int.mul_add d]
  omega


theorem Parts.smooth (h : Parts x (n+1) k) : lengthTV x n*lengthTV x n≤
    (k:Int)*(16*total (n+1) (sq x)) := by
  generalize z : n+1=w at h
  induction h generalizing n with
  | single f m p =>
    rw [show n=m by omega]
    simpa using walkCost f m p
  | @join f u m k head tail ih =>
    rw [show n=m+1+u by omega]
    have w : 0≤lengthTV f (m+1+u) := Int.add_nonneg
      (Int.add_nonneg (nn _) (nonneg _ _ (fun _ _ => nn _))) (nn _)
    rw [splitSum,Int.natCast_succ]
    exact joinCost w (combineWalk f m u) (by omega)
      (energyPos _ _) (energyPos _ (shift f (m+1))) (walkCost f m head) (ih rfl)

theorem ordered.affineOn {f : Seq} (h : ordered x n) (a b : Int) (pos : 0≤a)
    (eq : ∀ i, i≤n → f i=a*x i-b) : ordered f n := by
  rcases h with h|h
  · left
    intro i hi
    rw [eq _ (by omega),eq _ (by omega)]
    have := Int.mul_le_mul_of_nonneg_left (h i hi) pos
    omega
  right
  intro i hi
  rw [eq _ (by omega),eq _ (by omega)]
  have := Int.mul_le_mul_of_nonneg_left (h i hi) pos
  omega

theorem Parts.affineOn {f : Seq} (h : Parts x n k) (a b : Int) (pos : 0≤a)
    (eq : ∀ i, i<n → f i=a*x i-b) : Parts f n k := by
  induction h generalizing f with
  | single _ _ ord => exact .single _ _ (ord.affineOn a b pos (fun i hi => eq i (by omega)))
  | @join z u m s ord p ih =>
    exact .join (ord.affineOn a b pos (fun i hi => eq i (by omega)))
      (ih (fun i hi => eq (m+1+i) (by omega)))

theorem Parts.bound (h : Parts y W k) (pos : 0<W) :
    tv W y*tv W y≤16*(k:Int)*((W:Int)*cov W y y) := by
  have u : Parts (center W y) W k :=
    h.affineOn W (total W y) (by omega) (fun i hi => by rw [center,if_pos hi])
  cases W with
  | zero => omega
  | succ n =>
    have v := u.smooth
    rw [present,←centeredMass,show (16:Int)*k=k*16 by ac_rfl,Int.mul_assoc]
    exact v

#print axioms Parts.bound

end PatternBound
