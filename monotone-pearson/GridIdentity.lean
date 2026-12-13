import BlockError
import Screen
import MarginReverse

/-! Residual trends for all legal shifts. The approximation uses integer
    products of block sums with a shared denominator. Equal-length blocks
    admit one convolution at all aligned shifts. -/
namespace GridIdentity
open BlockError Screen MarginRows

def bias (W k : Nat) (x y : Seq) : Int :=
  4*total W (fun j => (j:Int)*x (k+j)) +
  4*(k:Int)*total W (residual y) +
  4*total W (fun j => (j:Int)*residual y j)

private theorem sumAdd (W : Nat) (f g : Seq) :
    total W (fun i => f i+g i)=total W f+total W g := by
  induction W with
  | zero => rfl
  | succ n ih => simp only [total,ih]; omega

private theorem sumSub (W : Nat) (f g : Seq) :
    total W (fun i => f i-g i)=total W f-total W g := by
  induction W with
  | zero => rfl
  | succ n ih => simp only [total,ih]; omega

private theorem sumMul (W : Nat) (c : Int) (f : Seq) :
    total W (fun i => c*f i)=c*total W f := by
  induction W with
  | zero => simp [total]
  | succ n ih => simp only [total,ih,Int.mul_add]

private theorem sumConst (W : Nat) (c : Int) :
    total W (fun _ => c)=(W:Int)*c := by
  induction W with
  | zero => simp [total]
  | succ n ih => simp [total,ih,Int.add_mul]

private theorem one (k j : Nat) (x y : Seq) :
    x (k+j)*y j=residual x (k+j)*residual y j+
      (4*((j:Int)*x (k+j)) + 4*(k:Int)*residual y j + 4*((j:Int)*residual y j)) := by
  have eq : x (k+j)*y j = x (k+j)*residual y j + 4*((j:Int)*x (k+j)) := by
    simp only [residual,trend,Int.mul_sub]
    rw [show x (k+j)*(4*(j:Int))=4*((j:Int)*x (k+j)) by ac_rfl]
    omega
  rw [eq,show residual x (k+j)=x (k+j)-(4*(k:Int)+4*(j:Int)) by
    simp only [residual,trend,Int.natCast_add,Int.mul_add]]
  simp only [Int.sub_mul,Int.add_mul,Int.mul_assoc]
  omega

/-- The trend correction depends on ordinary moments and the offset. -/
theorem splitDot (W k : Nat) (x y : Seq) :
    total W (fun j => x (k+j)*y j) =
      total W (fun j => residual x (k+j)*residual y j) + bias W k x y := by
  have eq := congrArg (total W) (funext (fun i => one k i x y))
  rw [sumAdd,sumAdd,sumAdd,sumMul,sumMul,sumMul] at eq
  exact eq

theorem center (W k : Nat) (x y : Seq) (a b : Int) :
    cov W (fun j => x (k+j)-a) (fun j => y j-b) = cov W (fun j => x (k+j)) y := by
  have identity (i : Nat) : (x (k+i)-a)*(y i-b) =
      x (k+i)*y i - b*x (k+i) - a*y i + a*b := by
    rw [Int.sub_mul,Int.mul_sub,Int.mul_sub,Int.mul_comm _ b]
    omega
  unfold cov
  rw [show (fun j => (x (k+j)-a)*(y j-b)) =
      (fun j => x (k+j)*y j-b*x (k+j)-a*y j+a*b) from funext identity]
  rw [sumAdd,sumSub,sumSub,sumMul,sumMul,sumConst,sumSub,sumSub,sumConst,sumConst]
  simp only [Int.mul_sub,Int.sub_mul,Int.mul_add,Int.add_mul]
  simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  omega

def residProxy : List (Nat × Nat) → Seq → Seq → Int
  | [],_,_ => 0
  | (n,a)::bs,u,v => (a:Int)*(total n u*total n v) + residProxy bs (move u n) (move v n)

def approx (bs : List (Nat × Nat)) (s : Int) (k : Nat) (x y : Seq) :=
  s*bias (size bs) k x y + residProxy bs (move (residual x) k) (residual y)

private theorem splitProduct (n m : Nat) (u v : Seq) :
    total (n+m) (fun i => u i*v i)=total n (fun i => u i*v i)+
    total m (fun i => move u n i*move v n i) := by
  induction m with
  | zero => simp [total]
  | succ m ih =>
    rw [← Nat.add_assoc,total,ih,total]
    unfold move; omega

private theorem block (n a : Nat) (s : Int) (eq : s=(a:Int)*(n:Int)) (u v : Seq)
    (hu : gentle n u) (hv : gentle n v) :
    let gap := s*total n (fun i => u i*v i) - (a:Int)*(total n u*total n v);
    -(s*weight n)≤12*gap ∧ 12*gap≤s*weight n := by
  intro gap
  have bound := residualBound n u v hu hv
  have val : gap=(a:Int)*cov n u v := by
    unfold gap cov
    rw [eq,Int.mul_sub,Int.mul_assoc]
  have lo := Int.mul_le_mul_of_nonneg_left (show -((n:Int)*weight n)≤
    12*cov n u v by omega) (Int.ofNat_nonneg a)
  have hi := Int.mul_le_mul_of_nonneg_left (show 12*cov n u v≤
    (n:Int)*weight n by omega) (Int.ofNat_nonneg a)
  rw [val,eq]
  simp only [Int.mul_neg,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at lo hi ⊢
  omega

theorem residualError (bs : List (Nat × Nat)) (s : Int) (u v : Seq)
    (sc : scaleOK s bs) (hu : gentle (size bs) u) (hv : gentle (size bs) v) :
    let gap := s*total (size bs) (fun i => u i*v i) - residProxy bs u v;
    -(s*volume bs)≤12*gap ∧ 12*gap≤s*volume bs := by
  induction bs generalizing u v with
  | nil => simp [size,total,residProxy,volume]
  | cons p bs ih =>
    obtain ⟨n,a⟩ := p
    simp only [size] at hu hv
    have front := block n a s (sc (n,a) (by simp)) u v
      (fun i hi => hu i (by omega)) (fun i hi => hv i (by omega))
    have rest := ih (move u n) (move v n) (fun p hp => sc p (by simp [hp]))
      (fun i hi => hu (n+i) (by omega)) (fun i hi => hv (n+i) (by omega))
    simp only [size,residProxy,volume,splitProduct,Int.mul_add]
    dsimp only at front rest
    omega

theorem certified (bs : List (Nat × Nat)) (s : Int) (k : Nat) (x y : Seq)
    (sc : scaleOK s bs) (hx : Steps x (k+size bs)) (hy : Steps y (size bs)) :
    let gap := s*total (size bs) (fun j => x (k+j)*y j) - approx bs s k x y
    12*(gap.natAbs:Int)≤s*volume bs := by
  intro gap
  have smallX : gentle (size bs) (move (residual x) k) := by
    intro i hi
    have := hx (k+i) (by omega)
    simp only [move,residual,trend,←Nat.add_assoc]
    omega
  have smallY : gentle (size bs) (residual y) := by
    intro i hi
    have := hy i hi
    unfold residual trend
    omega
  have h := residualError bs s _ _ sc smallX smallY
  have eq : gap=s*total (size bs) (fun j => move (residual x) k j*residual y j) -
      residProxy bs (move (residual x) k) (residual y) := by
    unfold gap approx
    rw [splitDot,Int.mul_add]
    unfold move
    omega
  dsimp only at h
  rw [eq]
  omega

def chunks (h : Nat) (u : Seq) : Seq := fun i => total h (move u (i*h))

def regular (h B : Nat) : List (Nat × Nat) := List.replicate B (h,1)

private theorem totalFront (B : Nat) (f : Seq) :
    total (B+1) f = f 0 + total B (fun j => f (j+1)) := by
  induction B with
  | zero => simp [total]
  | succ n ih =>
    change total (n+1) f + f (n+1) = f 0 + (total n (fun j => f (j+1)) + f (n+1))
    rw [ih]
    omega

private theorem chunksMove (h k : Nat) (u : Seq) :
    chunks h (move u (k*h))=move (chunks h u) k := by
  funext i
  unfold chunks move
  simp only [Nat.add_mul,Nat.add_assoc]

private theorem regularProxy (h B : Nat) (u v : Seq) :
    residProxy (regular h B) u v = total B (fun j => chunks h u j*chunks h v j) := by
  induction B generalizing u v with
  | zero => rfl
  | succ B ih =>
    have rep : regular h (B+1)=(h,1)::regular h B := by simp [regular,List.replicate_succ]
    rw [rep,residProxy,ih,totalFront]
    have first (f : Seq) : chunks h f 0=total h f := by unfold chunks move; simp
    have next (f : Seq) : chunks h (move f h) = fun j => chunks h f (j+1) := by
      funext j
      have z := congrFun (chunksMove h 1 f) j
      simpa only [Nat.one_mul,move,Nat.add_comm 1] using z
    rw [first,first,next,next]
    simp

theorem regularData (h B : Nat) :
    size (regular h B)=B*h ∧ volume (regular h B)=(B:Int)*weight h ∧
      scaleOK (h:Int) (regular h B) := by
  induction B with
  | zero => simp [regular,size,volume,scaleOK]
  | succ B ih =>
    obtain ⟨a,b,c⟩ := ih
    have rep : regular h (B+1)=(h,1)::regular h B := by simp [regular,List.replicate_succ]
    rw [rep,size,volume,a,b,Nat.succ_mul,Int.natCast_succ,Int.add_mul,Int.one_mul]
    refine ⟨by omega,by omega,?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl|mem
    · simp
    · exact c p mem

def readout (h B k : Nat) (x y : Seq) :=
  (h:Int)*bias (B*h) (k*h) x y + CorrelationKernel.conv (chunks h (residual x))
    (rev B (chunks h (residual y))) (B-1+k)

/-- A single convolution of the two chunk sequences recovers the
    approximate dot products at all shifts divisible by the block size. -/
theorem uniformGrid (h B k : Nat) (x y : Seq) (bp : 0<B) :
    approx (regular h B) h (k*h) x y=readout h B k x y := by
  unfold approx readout
  rw [(regularData h B).1,regularProxy,chunksMove,MarginRows.dot _ _ _ _ bp]
  rfl

theorem gridError (h B k : Nat) (x y : Seq) (bp : 0<B)
    (hx : Steps x (k*h+B*h)) (hy : Steps y (B*h)) :
    let gap := (h:Int)*total (B*h) (fun j => x (k*h+j)*y j) - readout h B k x y
    12*(gap.natAbs:Int) ≤ (h:Int)*((B:Int)*weight h) := by
  obtain ⟨len,vol,sc⟩ := regularData h B
  have b := certified (regular h B) h (k*h) x y sc (by rwa [len]) (by rwa [len])
  rw [len,vol,uniformGrid _ _ _ _ _ bp] at b
  exact b

def gridCross (h B k : Nat) (u v : Seq) :=
  CorrelationKernel.conv (chunks h u) (rev B (chunks h v)) (B-1+k)

theorem residualGrid (h B k : Nat) (u v : Seq) (bp : 0<B)
    (hu : gentle (k*h+B*h) u) (hv : gentle (B*h) v) :
    let gap := (h:Int)*total (B*h) (fun j => u (k*h+j)*v j) - gridCross h B k u v
    12*(gap.natAbs:Int) ≤ (h:Int)*((B:Int)*weight h) := by
  intro gap
  obtain ⟨len,vol,sc⟩ := regularData h B
  have a : gentle (size (regular h B)) (move u (k*h)) := by
    rw [len]; intro i hi; exact hu (k*h+i) (by omega)
  have b := residualError _ _ _ v sc a (by rwa [len])
  dsimp only at b
  unfold gap gridCross
  rw [MarginRows.dot _ _ _ _ bp]
  rw [len,vol,regularProxy,chunksMove] at b
  unfold move at b
  omega

/-- The template has B complete chunks and a tail of length t. The
    coefficients a and b are S/h and S/t respectively. For an empty
    tail b can be chosen arbitrarily. -/
def tailReadout (h B k t a b : Nat) (u v : Seq) : Int :=
  (a:Int)*gridCross h B k u v + (b:Int)*
    (total t (move u (k*h+B*h))*total t (move v (B*h)))

theorem residualTail (h B k t a b : Nat) (S : Int) (u v : Seq)
    (bp : 0<B) (ah : S=(a:Int)*h) (bt : t=0 ∨ S=(b:Int)*t)
    (hu : gentle (k*h+(B*h+t)) u) (hv : gentle (B*h+t) v) :
    let gap := S*total (B*h+t) (fun j => u (k*h+j)*v j) - tailReadout h B k t a b u v
    12*(gap.natAbs:Int) ≤ S*((B:Int)*weight h + weight t) := by
  intro gap
  let z := fun j => u (k*h+j)*v j
  let q := (h:Int)*total (B*h) z - gridCross h B k u v
  have bound : 12*(q.natAbs:Int) ≤ (h:Int)*((B:Int)*weight h) :=
    residualGrid h B k u v bp (fun i hi => hu i (by omega)) (fun i hi => hv i (by omega))
  have first := Int.mul_le_mul_of_nonneg_left bound (Int.ofNat_nonneg a)
  rw [←Int.mul_assoc _ (h:Int),←ah,
    show (a:Int)*(12*(q.natAbs:Int))=12*(((a:Int)*q).natAbs:Int) by
      rw [Int.natAbs_mul,Int.natCast_mul]
      change (a:Int)*(12*(q.natAbs:Int))=12*((a:Int)*(q.natAbs:Int))
      ac_rfl] at first
  let f := move u (k*h+B*h)
  let g := move v (B*h)
  let r := S*total t (fun i => f i*g i) - (b:Int)*(total t f*total t g)
  have second : -(S*weight t)≤12*r ∧ 12*r≤S*weight t := by
    rcases bt with empty|scale
    · subst t
      simp [r,weight,total]
    · exact block t b S scale f g (fun i hi => hu (k*h+B*h+i) (by omega))
        (fun i hi => hv (B*h+i) (by omega))
  have split : total (B*h+t) z = total (B*h) z+total t (fun i => f i*g i) := by
    have e := splitProduct (B*h) t (move u (k*h)) v
    unfold f g z move
    unfold move at e
    simpa only [Nat.add_assoc] using e
  have eq : gap=(a:Int)*q+r := by
    change S*total (B*h+t) z-((a:Int)*gridCross h B k u v +
      (b:Int)*(total t f*total t g))=_
    rw [split,Int.mul_add]
    unfold q r
    rw [Int.mul_sub,←Int.mul_assoc (a:Int) (h:Int),←ah]
    omega
  rw [eq,Int.mul_add]
  omega

#print axioms residualGrid
#print axioms residualTail
#print axioms regularData
#print axioms uniformGrid
#print axioms gridError
#print axioms splitDot
#print axioms center
#print axioms residualError
#print axioms certified
end GridIdentity
