import JointBinary
namespace TripleSearch.Joint
open BlockError Coherent CorrelationKernel MarginRaw PatternBound Trace

def vec (l : List Int) : Seq := fun i => l[i]?.getD 0

structure Tile where
  x : List Int
  y : List Int

def firstTile : Tile := ⟨[-1,1,-1,-1,-1,-1],[-10,7,-6,-5,-4,-3]⟩
def middleTile : Tile := ⟨[1,-1,1,1,-1,-1],[6,-9,8,3,-2,-7]⟩
def lastTile : Tile := ⟨[1,1,-1,-1,-1],[5,2,-1,-4,-7]⟩

def reverseTile (a : Tile) : Tile := ⟨a.x.reverse,a.y.reverse⟩
def allTiles := [firstTile,reverseTile firstTile,middleTile,reverseTile middleTile,
  lastTile,reverseTile lastTile]

def totalScore (d : Nat) (rev : Bool) : Int :=
  (allTiles.map fun a =>
    if rev then Trains.slide a.x.length d (vec a.x) (vec a.y)
    else Trains.slide a.x.length d (vec a.y) (vec a.x)).sum

def totalEnergy :=
  (allTiles.map fun a => Universal.energy (vec a.y) a.y.length).sum

theorem shapes : totalEnergy=1146 ∧
    (∀ a ∈ allTiles, a.x.length≤6 ∧ a.y.length=a.x.length ∧
      ∀ x ∈ a.x, x=1 ∨ x= -1) := by
  simp [allTiles,firstTile,middleTile,lastTile,reverseTile]
  decide +kernel

theorem zeroSlide (n d : Nat) (x y : Seq) (far : n≤d) :
    Trains.slide n d x y=0 := by
  have a : Trains.slide n d x y = total n (fun _ => 0) := by
    apply congrSum;intro i _
    rw [if_neg (by omega)]
  rw [a,Carrier.flat,Int.mul_zero]

theorem cancel (d : Nat) (rev : Bool) :
    totalScore d rev = if d=0 then 178 else 0 := by
  by_cases small : d<6
  · have z : ∀ j : Fin 6, ∀ b : Bool, totalScore j.val b=if j.val=0 then 178 else 0 := by
      decide +kernel
    exact z ⟨d,small⟩ rev
  rw [if_neg (by omega)]
  have z (ts : List Tile) (ok : ∀ a ∈ ts, a.x.length≤6) :
      (ts.map fun a =>
        if rev then Trains.slide a.x.length d (vec a.x) (vec a.y)
        else Trains.slide a.x.length d (vec a.y) (vec a.x)).sum=0 := by
    induction ts with
    | nil => rfl
    | cons a ts ih =>
      have e := ok a (by simp)
      rw [List.map_cons,List.sum_cons,ih (fun x hx => ok x (by simp [hx])),Int.add_zero]
      split <;> exact zeroSlide _ _ _ _ (by omega)
  exact z allTiles (fun a ha => (shapes.2 a ha).1)

#print axioms shapes
#print axioms zeroSlide
#print axioms cancel
end TripleSearch.Joint
