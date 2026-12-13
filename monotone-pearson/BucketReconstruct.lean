import BucketBridge
import SparseReadout

/-! Exact sparse inputs, causal convolution and the centered cubic.
    Larger event prefixes are harmless. -/
namespace BucketReconstruct
open CorrelationKernel BucketTail

def events (v : Seq) (U : Nat) : List Event :=
  ((List.range (U+1)).map (fun i => (i,d2 v i))).filter (fun e => e.2!=0)

private theorem eventSum (v : Seq) (U : Nat) (f : Event → Int)
    (zero : ∀ i, f (i,0)=0) :
    ((events v U).map f).sum=((List.range (U+1)).map (fun i => f (i,d2 v i))).sum := by
  unfold events
  generalize List.range (U+1)=l
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons,List.filter_cons,List.sum_cons]
    split
    · rw [List.map_cons,List.sum_cons,ih]
    · rename_i off
      have z : d2 v i=0 := by simpa using off
      rw [ih,z,zero,Int.zero_add]

private theorem snoc (xs : List Int) (z : Int) : (xs++[z]).sum=xs.sum+z := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih,Int.add_assoc]

private theorem truncate (U u : Nat) (le : u≤U) (f g : Seq)
    (same : ∀ i, i≤u → f i=g i) (off : ∀ i, u<i → f i=0) :
    ((List.range (U+1)).map f).sum=((List.range (u+1)).map g).sum := by
  induction U with
  | zero =>
    rw [show u=0 by omega]
    simpa only [List.range_succ,List.range_zero,List.nil_append,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,Int.add_zero] using same 0 (by omega)
  | succ U ih =>
    by_cases endp : U+1=u
    · rw [endp]
      exact congrArg List.sum (List.map_congr_left (fun i hi =>
        same i (Nat.le_of_lt_succ (List.mem_range.mp hi))))
    rw [List.range_succ,List.map_append,List.map_cons,List.map_nil,snoc,
      off _ (by omega),Int.add_zero,ih (by omega)]

private theorem scalar (f : Seq) (a : Int) (l : List Nat) :
    (l.map (fun i => a*f i)).sum=a*(l.map f).sum := by
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.map_cons,List.sum_cons,ih,Int.mul_add]

private theorem row (u i U : Nat) (y : Seq) (a : Int) (le : u≤U) :
    ((events y U).map (fun z => a*z.2*val (u+2) i z.1)).sum =
      if i≤u then a*conv (d2 y) SparseReadout.cubic (u-i) else 0 := by
  rw [eventSum _ _ _ (by intro j; simp)]
  by_cases early : i≤u
  · rw [if_pos early,conv_eq_sum,←scalar]
    apply truncate _ _ (by omega)
    · intro j hj
      simp only [shifted,if_pos (show i+j≤u by omega),
        show u-(i+j)=u-i-j by omega,Int.mul_assoc]
    · intro j hj
      simp [shifted,show ¬i+j≤u by omega]
  · rw [if_neg early]
    generalize List.range (U+1)=l
    induction l with
    | nil => rfl
    | cons j l ih =>
      simp only [List.map_cons,List.sum_cons,shifted,if_neg (show ¬i+j≤u by omega),Int.mul_zero]
      simp only [List.map_cons,List.sum_cons,shifted,if_neg (show ¬i+j≤u by omega),Int.mul_zero] at ih
      omega

private theorem recover (x y : Seq) (u : Nat) :
    conv (d2 x) (conv (d2 y) SparseReadout.cubic) u=6*conv x y u := by
  have transfer (f g : Seq) : conv (d f) g=conv f (d g) :=
    (d_conv_left f g).symm.trans (d_conv_right f g)
  have invert : conv (d4 y) SparseReadout.cubic=(fun j => 6*y j) := by
    funext j
    rw [conv_eq_sum,←SparseReadout.reconstruct]
  unfold d2
  rw [transfer,transfer,d_conv_left,d_conv_left]
  change conv x (conv (d4 y) SparseReadout.cubic) u=_
  rw [invert,conv_eq_sum,conv_eq_sum,←scalar]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  dsimp only
  ac_rfl

theorem reconstruct (x y : Seq) (u X Y : Nat) (left : u≤X) (right : u≤Y) :
    6*conv x y u=weighted (val (u+2)) (events x X) (events y Y) := by
  rw [←recover,conv_eq_sum,weighted]
  symm
  rw [eventSum x X _ (by
    intro i
    change ((events y Y).map (fun z => 0*z.2*val (u+2) i z.1)).sum=0
    rw [row _ _ _ _ _ right]
    split <;> simp)]
  apply truncate _ _ left
  · intro i hi
    exact (row u i Y y (d2 x i) right).trans (if_pos hi)
  · intro i hi
    exact (row u i Y y (d2 x i) right).trans (if_neg (by omega))

def interior (N : Nat) (xs : List Event) :=
  xs.filter (fun x => decide (2≤x.1 ∧ x.1<N))

def border (N : Nat) (xs : List Event) :=
  xs.filter (fun x => !decide (2≤x.1 ∧ x.1<N))

private theorem splitEvents (N : Nat) (xs : List Event) (f : Event → Int) :
    (xs.map f).sum=((border N xs).map f).sum+((interior N xs).map f).sum := by
  unfold border interior
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases inside : 2≤x.1 ∧ x.1<N
    · simp only [List.map_cons,List.sum_cons,List.filter_cons,decide_eq_true inside,
        Bool.not_true,if_true,Bool.false_eq_true,if_false]
      omega
    · simp only [List.map_cons,List.sum_cons,List.filter_cons,decide_eq_false inside,
        Bool.not_false,if_true,Bool.false_eq_true,if_false]
      omega

def edge (N M k : Nat) (xs ys : List Event) :=
  weighted (val k) (border N xs) ys + weighted (val k) (interior N xs) (border M ys)

theorem split (N M k : Nat) (xs ys : List Event) :
    weighted (val k) xs ys=edge N M k xs ys+
      weighted (val k) (interior N xs) (interior M ys) := by
  unfold edge weighted
  rw [splitEvents N xs,Int.add_assoc]
  congr 1
  generalize interior N xs=l
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [splitEvents M ys,ih]
    omega

theorem divided (x y : Seq) (u X Y N M : Nat) (left : u≤X) (right : u≤Y) :
    6*conv x y u=edge N M (u+2) (events x X) (events y Y)+
      weighted (val (u+2)) (interior N (events x X)) (interior M (events y Y)) :=
  (reconstruct _ _ _ _ _ left right).trans (split ..)

/-- Direct bound on the scaled discrete convolution after keeping
    the border exactly and using eleven coarse products inside. -/
theorem coarse (x y : Seq) (u X Y N M h : Nat)
    (left : u≤X) (right : u≤Y) (hp : 0<h) :
    let xs := interior N (events x X)
    let ys := interior M (events y Y)
    let z := edge N M (u+2) (events x X) (events y Y)
    (6*conv x y u-(z+BucketMoment.readout h ((u+2)/h) xs ys (u+2:Nat))).natAbs ≤
      BucketBridge.coarseMass h (u+2) xs ys*(h*(h-1)*(h-2)) := by
  intro xs ys z
  rw [divided _ _ _ _ _ N M left right,show ∀ a b c : Int, a+b-(a+c)=b-c from fun _ _ _ => by omega]
  exact BucketBridge.coarse _ _ _ _ hp

theorem fine (x y : Seq) (u X Y N M a h : Nat)
    (left : u≤X) (right : u≤Y) (lo : a≤u+2) (hi : u+2<a+h) :
    let xs := interior N (events x X)
    let ys := interior M (events y Y)
    let z := edge N M (u+2) (events x X) (events y Y)
    (6*conv x y u-(z+BucketBridge.fastReadout a (u+2) xs ys)).natAbs ≤
      (BucketBridge.fastMass (a+h) xs ys-BucketBridge.fastMass a xs ys)*(h*(h-1)*(h-2)) := by
  intro xs ys z
  rw [divided _ _ _ _ _ N M left right,show ∀ a b c : Int, a+b-(a+c)=b-c from fun _ _ _ => by omega]
  exact BucketBridge.fineFast _ _ _ _ _ lo hi

#print axioms reconstruct
#print axioms divided
#print axioms coarse
#print axioms fine
end BucketReconstruct
