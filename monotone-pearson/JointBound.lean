import JointAtom
namespace TripleSearch.Joint
open BlockError Coherent CorrelationKernel MarginRaw PatternBound Trace

variable {b D : Int} {l : List Sample}

theorem atom (bp : 2≤b) (ok : ∀ p ∈ l, Allowed D p) (ord : l.Pairwise (Far b))
    (x y : Seq) (bin : binary x) (n : Nat) (a d : Int)
    (aff : ∀ i, i<n+1 → y i=a+i*d) :
    let u := value x y (n+1) l
    b*b*(u*u)≤(b+8)*(b+8)*(D*D*total (n+1) (sq y)) := by
  let f := bandAt x y n
  have allowed : ∀ r ∈ l.map f, Valid (D*D*total (n+1) (sq y)) r := by
    intro r hr
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
    exact validBand x y bin n a d aff p (ok p hp)
  have sorted : (l.map f).Pairwise (Apart b) := by
    rw [List.pairwise_map]
    exact ord.imp (fun h => apartBand x y n h)
  have t := aggregate _ bp (Int.mul_nonneg (RampEnergy.sqn D) (energyPos _ _)) allowed sorted
  have g := squareMono (nn _) (absolute x y n l ok)
  rw [Lag.sqmag] at g
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_left g (RampEnergy.sqn b)) t

theorem addValue (x y : Seq) (n m : Nat) (l : List Sample) :
    value x y (n+m) l = value x y n l+value (shift x n) (shift y n) m l := by
  induction l with
  | nil => simp [value]
  | cons p l ih =>
    have a : delta x y (n+m) p = delta x y n p+delta (shift x n) (shift y n) m p := by
      rw [delta,splitProduct,splitProduct,delta,delta];omega
    simp only [value,List.map_cons,List.sum_cons] at ih ⊢
    rw [a,Int.mul_add,ih];omega

/-- The same template must finance all prescribed, separated lags.
No assumptions on spacing or ordering of the starts are made. -/
theorem upper (bp : 2≤b) (ok : ∀ p ∈ l, Allowed D p) (ord : l.Pairwise (Far b))
    {y : Seq} {n k : Nat} (ap : Ledger.AP y n k) (x : Seq) (bin : binary x) :
    let u := value x y n l
    b*b*(u*u)≤(k:Int)*((b+8)*(b+8)*(D*D*total n (sq y))) := by
  have z (rs : List Sample) : (rs.map (fun _ => (0:Int))).sum=0 := by
    induction rs with
    | nil => rfl
    | cons _ _ ih => simp [ih]
  induction ap generalizing x with
  | nil => simp [value,delta,product,total,z]
  | @atom y n a d aff =>
    cases n with
    | zero => simp [value,delta,product,total,z]
    | succ n =>
      rw [Int.natCast_one]
      simpa only [Int.one_mul] using atom bp ok ord x y bin n a d aff
  | @join y n m k r _ _ ih it =>
    dsimp only
    rw [addValue,Int.natCast_add,splitSum,Int.mul_add (D*D),Int.mul_add ((b+8)*(b+8))]
    have nn (z : Seq) (t : Nat) : 0≤(b+8)*(b+8)*(D*D*total t (sq z)) :=
      Int.mul_nonneg (RampEnergy.sqn _) (Int.mul_nonneg (RampEnergy.sqn _) (energyPos _ _))
    exact Lag.glue _ _ _ _ _ _ _ (by have := lead bp;omega)
      (by omega) (by omega) (nn _ _) (nn _ _) (ih x bin) (it (shift x n) (fun i => bin _))

#print axioms atom
#print axioms addValue
#print axioms upper
end TripleSearch.Joint
