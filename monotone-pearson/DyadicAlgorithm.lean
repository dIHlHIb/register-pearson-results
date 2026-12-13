import DyadicProducts
import DyadicPath
import MarginUpper

/-! Certified window decisions using products alone. The first level
    reads the coarse prefix and two absolute diagonals. Every later
    level uses only folded hash products and the previous report. -/
namespace DyadicAlgorithm
open DyadicPath DyadicRoutes
open BucketTail (Event)
open BucketReconstruct (events interior edge)
open CorrelationKernel (Seq conv)
open BlockError (total cov steepVariance)
open MarginRaw (shift energy accepted Instance)
open MarginRows (rev dot)

def stepProduct (k : Nat) (xs ys : List Event) (h a D M : Nat) (prev : Node) : Node :=
  let u := DyadicProducts.totalMass h k a D M xs ys
  let δ := u all-prev.low
  let upper := u (selected h k)
  let z := DyadicProducts.global h k a D M xs ys
  ⟨upper-δ,upper,prev.shift+z,δ⟩

theorem stepProductEq (k : Nat) (xs ys : List Event) (h a D M : Nat) (prev : Node)
    (mp : 2≤M) :
    stepProduct k xs ys h a D M prev=step k xs ys h a D M prev := by
  simp only [stepProduct,step,DyadicProducts.totalMass,cost,
    DyadicProducts.massProduct h k a D M xs ys _ mp,DyadicProducts.globalEq h k a D M xs ys mp]

def runProduct (k : Nat) (xs ys : List Event) (b : Plan) : Nat → Node
  | 0 => start k xs ys (b.width 0)
  | j+1 => stepProduct k xs ys (b.width (j+1)) (b.a j) (b.D j) (b.M j)
      (runProduct k xs ys b j)

def Slots (b : Plan) (d : Nat) := ∀ j, j<d → 2≤b.M j

theorem runProductEq (k : Nat) (xs ys : List Event) (b : Plan) (d : Nat) (ok : Slots b d) :
    runProduct k xs ys b d=run k xs ys b d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [runProduct,run,stepProductEq _ _ _ _ _ _ _ _ (ok d (by omega)),
      ih (fun j hj => ok j (by omega))]

def spentProduct (k : Nat) (xs ys : List Event) (b : Plan) (d : Nat) :=
  ((List.range d).map (fun j => b.width j^3*(runProduct k xs ys b (j+1)).slack)).sum

theorem spentProductEq (k : Nat) (xs ys : List Event) (b : Plan) (d : Nat) (ok : Slots b d) :
    spentProduct k xs ys b d=spent k xs ys b d := by
  unfold spentProduct spent
  apply congrArg List.sum
  apply List.map_congr_left
  intro j hj
  have := List.mem_range.mp hj
  rw [runProductEq _ _ _ _ _ (fun l hl => ok l (by omega))]

def budgetProduct (k : Nat) (xs ys : List Event) (b : Plan) (d : Nat) :=
  DyadicTerminal.radius (spentProduct k xs ys b d) (runProduct k xs ys b d).high (b.width d)

theorem budgetProductEq (k : Nat) (xs ys : List Event) (b : Plan) (d : Nat) (ok : Slots b d) :
    budgetProduct k xs ys b d=budget k xs ys b d := by
  rw [budgetProduct,budget,spentProductEq _ _ _ _ _ ok,runProductEq _ _ _ _ _ ok]

/-- All the stopping tests can be applied to the product reports. -/
def Certified (k : Nat) (xs ys : List Event) (b : Plan) (d W G : Nat) :=
  b.Valid d ∧ Slots b d ∧
    (∀ j, j<d → 64*G*b.width j^3*(runProduct k xs ys b (j+1)).slack*2^j≤W^3) ∧
    16*G*(runProduct k xs ys b d).high*b.width d*(b.width d-1)*(b.width d-2)≤6*W^3

theorem certifiedIff (k : Nat) (xs ys : List Event) (b : Plan) (d W G : Nat) :
    Certified k xs ys b d W G ↔ Slots b d ∧ Verified k xs ys b d W G := by
  constructor
  · rintro ⟨valid,slots,inner,leaf⟩
    refine ⟨slots,valid,?_,?_⟩
    · intro j hj
      have e := inner j hj
      rw [runProductEq _ _ _ _ _ (fun l hl => slots l (by omega))] at e
      exact e
    · rw [runProductEq _ _ _ _ _ slots] at leaf
      exact leaf
  · rintro ⟨slots,valid,inner,leaf⟩
    refine ⟨valid,slots,?_,?_⟩
    · intro j hj
      rw [runProductEq _ _ _ _ _ (fun l hl => slots l (by omega))]
      exact inner j hj
    · rw [runProductEq _ _ _ _ _ slots]
      exact leaf

/-- Exact border contribution plus the corrected interior, scaled by six. -/
def dotProduct (x y : Seq) (u X Y N M : Nat) (b : Plan) (d : Nat) :=
  let xs := events x X
  let ys := events y Y
  edge N M (u+2) xs ys+
    (runProduct (u+2) (interior N xs) (interior M ys) b d).shift

theorem dotProductEq (x y : Seq) (u X Y N M : Nat) (b : Plan) (d : Nat) (ok : Slots b d) :
    dotProduct x y u X Y N M b d=dotEstimate x y u X Y N M b d := by
  simp only [dotProduct,dotEstimate,runProductEq _ _ _ _ _ ok]

def WindowCertified (x y : Seq) (W n i : Nat) (b : Plan) (d G : Nat) :=
  Certified (W-1+i+2) (interior (n+W) (events x (n+W+1)))
    (interior W (events (rev W y) (n+W+1))) b d W G

/-- Classification at both extremes of the estimated covariance interval. -/
def endpoints (x y : Seq) (W n i : Nat) (b : Plan) (d : Nat) (p q : Int) :=
  let E := budgetProduct (W-1+i+2) (interior (n+W) (events x (n+W+1)))
    (interior W (events (rev W y) (n+W+1))) b d
  let proxy := dotProduct x (rev W y) (W-1+i) (n+W+1) (n+W+1) (n+W) W b d
  let z := DyadicTerminal.estimate W proxy (total W (shift x i)) (total W y)
  let test := MarginGap.test (6*p) q (energy x y W i)
  (test (6*(z-((W*E:Nat):Int))),test (6*(z+((W*E:Nat):Int))))

theorem decision {x y : Seq} {W n r s G i : Nat} {p q : Int} {b : Plan} {d : Nat}
    (input : Instance x y W n r s G p q) (hi : i≤n)
    (good : WindowCertified x y W n i b d G) :
    endpoints x y W n i b d p q=(accepted x y W p q i,accepted x y W p q i) := by
  obtain ⟨slots,verified⟩ := (certifiedIff _ _ _ _ _ _ _).mp good
  have wp := input.wide
  have hx := steepVariance W _ (MarginRaw.shiftSteps input.text hi).steep
  have hy := steepVariance W _ input.template.steep
  have centered :
      DyadicTerminal.centered W (conv x (rev W y) (W-1+i))
        (total W (shift x i)) (total W y)=cov W (shift x i) y := by
    rw [dot x y W i (by omega)]
    rfl
  have gap := input.gap i hi
  rw [←centered] at gap
  have eq := DyadicPath.decision x (rev W y) (W-1+i) (n+W+1) (n+W+1) (n+W) W b d W G
    _ _ p q _ _ (by omega) (by omega) wp input.pos hx hy input.threshold.1 input.threshold.2.2
    gap verified
  dsimp only at eq
  rw [centered] at eq
  simp only [endpoints,budgetProductEq _ _ _ _ _ slots,dotProductEq _ _ _ _ _ _ _ _ _ slots]
  exact Prod.ext eq.1 eq.2

/-- The guard checks only finitely many parameters and observed reports. -/
instance windowCheck (x y : Seq) (W n i : Nat) (b : Plan) (d G : Nat) :
    Decidable (WindowCertified x y W n i b d G) := by
  unfold WindowCertified Certified Plan.Valid Slots
  infer_instance

def fallback : Plan := ⟨fun _ => 1,fun _ => 1,fun _ => 1,fun _ => 2⟩

theorem fallbackCertified (x y : Seq) (W n i G : Nat) :
    WindowCertified x y W n i fallback 0 G := by
  simp [WindowCertified,Certified,Plan.Valid,Slots,fallback]

/-- A failed guard can always be handled by a unit-width prefix product.
    This branch provides correctness, with no claim of a speedup. -/
def safeEndpoints (x y : Seq) (W n i : Nat) (b : Plan) (d G : Nat) (p q : Int) :=
  if WindowCertified x y W n i b d G then endpoints x y W n i b d p q
  else endpoints x y W n i fallback 0 p q

theorem safeDecision {x y : Seq} {W n r s G i : Nat} {p q : Int}
    (input : Instance x y W n r s G p q) (hi : i≤n) (b : Plan) (d : Nat) :
    safeEndpoints x y W n i b d G p q=(accepted x y W p q i,accepted x y W p q i) := by
  unfold safeEndpoints
  split
  · exact decision input hi (by assumption)
  · exact decision input hi (fallbackCertified _ _ _ _ _ _)

theorem allWindows {x y : Seq} {W n r s G : Nat} {p q : Int}
    (input : Instance x y W n r s G p q) (b : Nat → Plan) (d : Nat → Nat) :
    (List.range (n+1)).map (fun i => (safeEndpoints x y W n i (b i) (d i) G p q).1)=
      (List.range (n+1)).map (accepted x y W p q) := by
  apply List.map_congr_left
  intro i hi
  rw [safeDecision input (Nat.le_of_lt_succ (List.mem_range.mp hi))]

#print axioms safeDecision
#print axioms allWindows
#print axioms stepProductEq
#print axioms runProductEq
#print axioms certifiedIff
#print axioms decision
end DyadicAlgorithm
