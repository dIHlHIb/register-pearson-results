import MarginSpline
import EventMass
import LocalDegree
import WindowPartition

/-! One monotone integer potential counts the capped fourth-difference
    mass and both sliding window boundaries. -/
namespace MarginEngine
open MarginSpline CorrelationKernel PieceSigns LocalDegree EventMass WindowPartition

def data (x y : Seq) (W : Nat) : Seq := fun i => 6*conv x y (W-1+i)

def robust (x y : Seq) (W n G : Nat) (s e p q : Int) : Prop :=
  ∀ i, i≤n → ∀ f : Seq, 8*G*(data x y W i-f i).natAbs ≤ 6*W^3 →
    gate x W s e p q (data x y W) i=gate x W s e p q f i

def potential (x y : Seq) (W A i : Nat) :=
  prefixMass (d4 (conv x y)) A (W-1+i+1) +
    (A+1)*(prefixMass (d2 x) 0 (i+1)+prefixMass (d2 x) 0 (i+W+1))

theorem increasing (x y : Seq) (W A : Nat) {i j : Nat} (ij : i≤j) :
    potential x y W A i ≤ potential x y W A j := by
  unfold potential
  exact Nat.add_le_add (massMono _ _ (by omega))
    (Nat.mul_le_mul_left _ (Nat.add_le_add (massMono _ _ (by omega)) (massMono _ _ (by omega))))

def edge (r s : Nat) := 24*r+16*s+24

theorem costBound {x y : Seq} {W n r s : Nat}
    (hx : Budget x (n+W+1) (4*r) 4)
    (hy : Budget y (n+W+1) (4*s) 4) (A : Nat) :
    potential x y W A n ≤ 16*(r*s)+(A+1)*edge r s := by
  have c := convolved x y A _ _ _ _ _ hx hy
  have d := single x 0 _ _ _ hx
  change prefixMass (d4 (conv x y)) A (n+W+1) ≤ _ at c
  change prefixMass (d2 x) 0 (n+W+1) ≤ _ at d
  have start := massMono (d2 x) 0 (show n+1≤n+W+1 by omega)
  have stop := massMono (d4 (conv x y)) A (show W-1+n+1≤n+W+1 by omega)
  have eq : 4*r*(4*s) = 16*(r*s) := by change _=(4*4)*(r*s); ac_rfl
  rw [eq] at c
  have bound : 4*(4*s)+4*(4*r)+4*4+
      (prefixMass (d2 x) 0 (n+1)+prefixMass (d2 x) 0 (n+W+1))≤edge r s := by
    unfold edge; omega
  have := Nat.mul_le_mul_left (A+1) bound
  rw [Nat.mul_add] at this
  unfold potential
  omega

private theorem agree {f g : Nat → Bool} (o n : Nat)
    (ok : ∀ i, o≤i → i≤o+n → f i=g i) :
    switches n (fun i => f (o+i))=switches n (fun i => g (o+i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [switches,switches,ih (fun i lo hi => ok i lo (by omega)),
      ok (o+n) (by omega) (by omega),ok (o+(n+1)) (by omega) (by omega)]

theorem shortPiece {x y : Seq} {W n A o l h : Nat} {s e p q : Int}
    (top : o+l≤n) (span : l<h)
    (low : potential x y W A (o+l)≤potential x y W A o+A)
    (stable : ∀ i, i≤n → ∀ f : Seq, (data x y W i-f i).natAbs≤A*(6*h^3) →
      gate x W s e p q (data x y W) i=gate x W s e p q f i) :
    switches l (fun i => gate x W s e p q (data x y W) (o+i))≤9 := by
  have a := massMono (d4 (conv x y)) A (show W-1+o+1≤W-1+(o+l)+1 by omega)
  have b := massMono (d2 x) 0 (show o+1≤o+l+1 by omega)
  have c := massMono (d2 x) 0 (show o+W+1≤o+l+W+1 by omega)
  unfold potential at low
  let v := fun i => prefixMass (d2 x) 0 (i+1)+prefixMass (d2 x) 0 (i+W+1)
  have eq : v (o+l)=v o := by
    by_cases lt : v o < v (o+l)
    · have more := Nat.mul_le_mul_left (A+1) lt
      rw [Nat.mul_succ] at more
      unfold v at more
      omega
    · unfold v at *; omega
  have z := eq
  unfold v at z
  change _ + (A+1)*v (o+l)≤_+(A+1)*v o+A at low
  rw [eq] at low
  let f := fun j => frozen (conv x y) (W-1+o) (W-1+j)
  have piece : ∀ i, o≤i → i≤o+l →
      gate x W s e p q (data x y W) i=gate x W s e p q f i := by
    intro i left right
    apply stable i (by omega)
    have bound := massMono (d4 (conv x y)) A (show W-1+i+1≤W-1+(o+l)+1 by omega)
    exact error _ A h (W-1+o) (W-1+i) (by omega) (by omega)
  rw [agree o l piece]
  apply localSwitch
  · exact fun i lo _ => degree _ _ _ i lo
  · intro i lo hi
    have := massMono (d2 x) 0 (show o+1≤i by omega)
    exact noHit _ 0 (show i<o+l+1 by omega) (by omega)
  · intro i lo hi
    have := massMono (d2 x) 0 (show o+W+1≤i+W by omega)
    exact noHit _ 0 (show i+W<o+l+W+1 by omega) (by omega)

theorem exactCount {x y : Seq} {W n r s : Nat}
    (hx : Budget x (n+W+1) (4*r) 4) (hy : Budget y (n+W+1) (4*s) 4)
    (u e p q : Int) :
    runs n (gate x W u e p q (data x y W))≤5*(1+16*(r*s)+edge r s) := by
  have b := partition (gate x W u e p q (data x y W)) (potential x y W 0) n (n+1) 0
    (by omega) (fun i j ij _ => increasing _ _ _ _ ij)
    (fun o l hl len h => shortPiece hl len h (by
      intro i _ f err
      have same : data x y W i=f i := by omega
      unfold gate
      rw [same]))
  rw [Nat.div_eq_of_lt (by omega : n<n+1),Nat.div_one] at b
  have := costBound hx hy 0
  omega

theorem approxCount {x y : Seq} {W n r s G : Nat} {u e p q : Int}
    (hx : Budget x (n+W+1) (4*r) 4) (hy : Budget y (n+W+1) (4*s) 4)
    (wp : 0<W) (nw : n≤W) (gp : 0<G) (st : robust x y W n G u e p q)
    (B : Nat) (bp : 0<B) (bal : 16*(r*s)*G≤B^4) :
    runs n (gate x W u e p q (data x y W)) ≤ 5*(1+65*B+edge r s) := by
  apply cost _ (potential x y W (quota W B G)) _ W B G (16*(r*s)) (edge r s)
    wp bp gp nw bal (costBound hx hy _) (fun i j ij _ => increasing _ _ _ _ ij)
  intro o l hl len h
  apply shortPiece hl len h
  intro i top f err
  apply st i top
  have bound : 8*G*(width W B)^3*quota W B G≤W^3 := Nat.mul_div_le _ _
  calc
    _ ≤ 8*G*(quota W B G*(6*width W B^3)) := Nat.mul_le_mul_left _ err
    _ = 6*(8*G*(width W B)^3*quota W B G) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ bound

#print axioms costBound
#print axioms shortPiece
#print axioms exactCount
#print axioms approxCount
end MarginEngine
