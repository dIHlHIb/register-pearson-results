import DyadicRoutes
import DyadicTerminal
import BucketReconstruct

/-! A full certificate for one sampled convolution. Start with the
    coarse prefix products, use only measured lower/upper counts and
    signed hash corrections thereafter, then restore exact border terms.
    Multipliers may depend arbitrarily on all previous measurements. -/
namespace DyadicPath
open BucketTail DyadicRoutes
open BucketReconstruct (edge interior events)
open CorrelationKernel (Seq conv)

structure Plan where
  width : Nat → Nat
  a : Nat → Nat
  D : Nat → Nat
  M : Nat → Nat

def Plan.Valid (p : Plan) (n : Nat) :=
  (∀ j, j≤n → 0<p.width j) ∧
  ∀ j, j<n → p.width j=2*p.width (j+1) ∧ 0<p.D j

structure Node where
  low : Nat
  high : Nat
  shift : Int
  slack : Nat

def start (k : Nat) (xs ys : List Event) (h : Nat) : Node :=
  let m := BucketBridge.coarseMass h k xs ys
  ⟨m,m,BucketMoment.readout h (k/h) xs ys k,0⟩

def step (k : Nat) (xs ys : List Event) (h a D M : Nat) (prev : Node) : Node :=
  let f := hashed a D M
  let δ := cost h k xs ys f all-prev.low
  let upper := cost h k xs ys f (selected h k)
  let z := DyadicNoise.orient h k
    (DyadicNoise.estimate h k xs ys (probe h k f (corr h k)))
  ⟨upper-δ,upper,prev.shift+z,δ⟩

def run (k : Nat) (xs ys : List Event) (p : Plan) : Nat → Node
  | 0 => start k xs ys (p.width 0)
  | j+1 => step k xs ys (p.width (j+1)) (p.a j) (p.D j) (p.M j) (run k xs ys p j)

def spent (k : Nat) (xs ys : List Event) (p : Plan) (n : Nat) :=
  ((List.range n).map (fun j => p.width j^3*(run k xs ys p (j+1)).slack)).sum

def Invariant (k : Nat) (xs ys : List Event) (h E : Nat) (v : Node) :=
  v.low≤mass h k xs ys ∧ mass h k xs ys≤v.high ∧
  (weighted (approx h k) xs ys-v.shift).natAbs≤E

theorem initial (k : Nat) (xs ys : List Event) (h : Nat) :
    Invariant k xs ys h 0 (start k xs ys h) := by
  have eq : BucketMoment.readout h (k/h) xs ys k=weighted (approx h k) xs ys := by
    rw [←BucketMoment.earlier]
    unfold weighted
    apply congrArg List.sum
    apply List.map_congr_left
    intro x _
    apply congrArg List.sum
    apply List.map_congr_left
    intro y _
    unfold approx
    have same (z : Int) : BucketMoment.cubic z=poly z := by
      simp only [BucketMoment.cubic,poly,Int.pow_succ,Int.pow_zero,Int.one_mul]
    rw [same]
    split <;> simp
  simp only [Invariant,start,BucketBridge.coarseExact,eq,Int.sub_self,Int.natAbs_zero,
    Nat.le_refl,and_self]

theorem next (k : Nat) (xs ys : List Event) (h a D M E : Nat) (prev : Node)
    (hp : 0<h) (dp : 0<D) (good : Invariant k xs ys (2*h) E prev) :
    let v := step k xs ys h a D M prev
    Invariant k xs ys h (E+(2*h)^3*v.slack) v := by
  obtain ⟨low,_,old⟩ := good
  obtain ⟨_,lower,upper,new⟩ := hashLookup h k a D M xs ys hp dp prev.low low
  refine ⟨lower,upper,?_⟩
  have chain (x y z w : Int) :
      (x-(w+z)).natAbs≤(y-w).natAbs+(x-(y+z)).natAbs := by
    rw [show x-(w+z)=(y-w)+(x-(y+z)) by omega]
    exact Int.natAbs_add_le _ _
  unfold step
  dsimp only
  rw [Nat.mul_comm ((2*h)^3)]
  exact Nat.le_trans (chain _ _ _ _) (Nat.add_le_add old new)

private theorem snoc (xs : List Nat) (a : Nat) : (xs++[a]).sum=xs.sum+a := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.add_assoc]

theorem valid (k : Nat) (xs ys : List Event) (p : Plan) (n : Nat)
    (ok : p.Valid n) :
    Invariant k xs ys (p.width n) (spent k xs ys p n) (run k xs ys p n) := by
  induction n with
  | zero => exact initial k xs ys _
  | succ n ih =>
    have old := ih ⟨fun j hj => ok.1 j (by omega),fun j hj => ok.2 j (by omega)⟩
    obtain ⟨halve,pos⟩ := ok.2 n (by omega)
    rw [halve] at old
    have price : spent k xs ys p (n+1)=spent k xs ys p n +
        (2*p.width (n+1))^3*(run k xs ys p (n+1)).slack := by
      unfold spent
      rw [List.range_succ,List.map_append,List.map_cons,List.map_nil,snoc,halve]
    rw [price]
    exact next _ _ _ _ _ _ _ _ _ (ok.1 _ (Nat.le_refl _)) pos old

def budget (k : Nat) (xs ys : List Event) (p : Plan) (n : Nat) :=
  DyadicTerminal.radius (spent k xs ys p n) (run k xs ys p n).high (p.width n)

theorem interiorBound (k : Nat) (xs ys : List Event) (p : Plan) (n : Nat)
    (ok : p.Valid n) :
    (weighted (val k) xs ys-(run k xs ys p n).shift).natAbs ≤ budget k xs ys p n := by
  obtain ⟨_,high,err⟩ := valid k xs ys p n ok
  have tail := aggregate (p.width n) k xs ys (ok.1 n (Nat.le_refl _))
  have bound := Nat.le_trans tail (Nat.mul_le_mul_right _ high)
  have chain (x y z : Int) : (x-z).natAbs≤(y-z).natAbs+(x-y).natAbs := by
    rw [show x-z=(y-z)+(x-y) by omega]
    exact Int.natAbs_add_le _ _
  unfold budget DyadicTerminal.radius
  simp only [Nat.mul_assoc] at bound ⊢
  exact Nat.le_trans (chain _ _ _) (Nat.add_le_add err bound)

def dotEstimate (x y : Seq) (u X Y N M : Nat) (p : Plan) (n : Nat) :=
  let xs := events x X
  let ys := events y Y
  edge N M (u+2) xs ys+
    (run (u+2) (interior N xs) (interior M ys) p n).shift

theorem convolution (x y : Seq) (u X Y N M : Nat) (p : Plan) (n : Nat)
    (left : u≤X) (right : u≤Y) (ok : p.Valid n) :
    (6*conv x y u-dotEstimate x y u X Y N M p n).natAbs≤
      budget (u+2) (interior N (events x X)) (interior M (events y Y)) p n := by
  rw [BucketReconstruct.divided _ _ _ _ _ N M left right]
  unfold dotEstimate
  dsimp only
  rw [show ∀ a b c : Int, a+b-(a+c)=b-c from fun _ _ _ => by omega]
  exact interiorBound _ _ _ _ _ ok

/-- Both stopping conditions depend only on observed reports. -/
def Verified (k : Nat) (xs ys : List Event) (p : Plan) (n W G : Nat) :=
  p.Valid n ∧
    (∀ j, j<n → 64*G*p.width j^3*(run k xs ys p (j+1)).slack*2^j≤W^3) ∧
    16*G*(run k xs ys p n).high*p.width n*(p.width n-1)*(p.width n-2)≤6*W^3

theorem radiusBound {k W G n : Nat} {xs ys : List Event} {p : Plan}
    (wp : 2≤W) (good : Verified k xs ys p n W G) :
    4*G*budget k xs ys p n<6*W^3 :=
  DyadicTerminal.cap wp
    (DyadicBudget.path p.width (fun j => (run k xs ys p (j+1)).slack) n good.2.1) good.2.2

theorem endToEnd (x y : Seq) (u X Y N M : Nat) (p : Plan) (n W G : Nat)
    (left : u≤X) (right : u≤Y) (wp : 2≤W)
    (good : Verified (u+2) (interior N (events x X)) (interior M (events y Y)) p n W G) :
    let E := budget (u+2) (interior N (events x X)) (interior M (events y Y)) p n
    (6*conv x y u-dotEstimate x y u X Y N M p n).natAbs≤E ∧ 4*G*E<6*W^3 :=
  ⟨convolution _ _ _ _ _ _ _ _ _ left right good.1,radiusBound wp good⟩

/-- Given a true normalized gap, both ends of the certified interval
    return the exact threshold decision. -/
theorem decision (x y : Seq) (u X Y N M : Nat) (p : Plan) (n W G : Nat)
    (vx vy a b sx sy : Int) (left : u≤X) (right : u≤Y) (wp : 2≤W) (gp : 0<G)
    (hx : 9*((W:Int)*BlockError.weight W)≤12*vx)
    (hy : 9*((W:Int)*BlockError.weight W)≤12*vy)
    (pp : 0≤a) (qp : 0<b)
    (gap : MarginGap.Gap G a b (vx*vy) (6*DyadicTerminal.centered W (conv x y u) sx sy))
    (good : Verified (u+2) (interior N (events x X)) (interior M (events y Y)) p n W G) :
    let E := budget (u+2) (interior N (events x X)) (interior M (events y Y)) p n
    let c := DyadicTerminal.centered W (conv x y u) sx sy
    let z := DyadicTerminal.estimate W (dotEstimate x y u X Y N M p n) sx sy
    MarginGap.test (6*a) b (vx*vy) (6*(z-((W*E:Nat):Int)))=MarginGap.test a b (vx*vy) (6*c) ∧
    MarginGap.test (6*a) b (vx*vy) (6*(z+((W*E:Nat):Int)))=MarginGap.test a b (vx*vy) (6*c) := by
  have bound := endToEnd x y u X Y N M p n W G left right wp good
  exact GridGate.both wp (by decide : 0<6) gp hx hy pp qp gap
    (DyadicTerminal.propagate sx sy bound.1) bound.2

#print axioms radiusBound
#print axioms endToEnd
#print axioms decision
#print axioms initial
#print axioms next
#print axioms valid
#print axioms interiorBound
#print axioms convolution
end DyadicPath
