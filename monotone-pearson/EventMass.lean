import CorrelationKernel

/-! Capped variation of the fourth difference of an integer convolution.
    The ordinary part is charged by its total variation. For exceptional
    input samples, only the number of possible partners matters. -/
namespace EventMass
open CorrelationKernel

def wt (A : Nat) (z : Int) : Nat := min (A+1) z.natAbs

def Budget (x : Seq) (n r e : Nat) : Prop :=
  ∃ b : Nat → Bool, ((List.range n).map (fun i => if b i then 0 else (d2 x i).natAbs)).sum ≤ r ∧
    ((List.range n).map (fun i => if b i then 1 else 0)).sum ≤ e

private def total (n : Nat) (f : Nat → Nat) := ((List.range n).map f).sum

private theorem splitHead (n : Nat) (f : Nat → Nat) :
    total (n+1) f=f 0+total n (fun i => f (i+1)) := by
  unfold total
  rw [List.range_succ_eq_map]
  simp [List.map_map,Function.comp_def]

private theorem extend (n : Nat) (f : Nat → Nat) :
    total n f ≤ total (n+1) f := by
  induction n generalizing f with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [splitHead,splitHead (n+1) f]
    exact Nat.add_le_add_left (ih _) _

private theorem totalAdd (n : Nat) (f g : Nat → Nat) :
    total n (fun i => f i+g i)=total n f+total n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [splitHead,splitHead n f,splitHead n g,ih]
    omega

private theorem totalMul (n k : Nat) (f : Nat → Nat) :
    total n (fun i => k*f i)=k*total n f := by
  induction n generalizing f with
  | zero => simp [total]
  | succ n ih => rw [splitHead,splitHead n f,ih,Nat.mul_add]

private theorem totalMulR (n : Nat) (f : Nat → Nat) (k : Nat) :
    total n (fun i => f i*k)=total n f*k := by
  simpa only [Nat.mul_comm k] using totalMul n k f

private theorem totalLe (n : Nat) (f g : Nat → Nat) (h : ∀ i, f i≤g i) :
    total n f ≤ total n g := by
  induction n generalizing f g with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [splitHead,splitHead n g]
    exact Nat.add_le_add (h 0) (ih _ _ (fun i => h (i+1)))

theorem subadditive (F : Nat) (a b : Int) : wt F (a+b) ≤ wt F a + wt F b := by
  have := Int.natAbs_add_le a b
  unfold wt
  omega

private theorem peel (F n : Nat) (f g : Seq) :
    total (n+1) (fun i => wt F (conv f g i)) ≤
      total (n+1) (fun i => wt F (f 0*g i)) +
      total n (fun i => wt F (conv (fun j => f (j+1)) g i)) := by
  rw [splitHead,splitHead n (fun i => wt F (f 0*g i)),conv,Nat.add_assoc]
  apply Nat.add_le_add_left
  rw [←totalAdd]
  apply totalLe
  intro i
  rw [conv]
  exact subadditive _ _ _

private theorem rectangle (F n : Nat) (f g : Seq) :
    total n (fun i => wt F (conv f g i)) ≤
      total n (fun i => total n (fun j => wt F (f i*g j))) := by
  induction n generalizing f with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    apply Nat.le_trans (peel F n f g)
    rw [splitHead n (fun i => total (n+1) (fun j => wt F (f i*g j)))]
    apply Nat.add_le_add_left
    apply Nat.le_trans (ih (fun i => f (i+1)))
    exact totalLe _ _ _ (fun _ => extend _ _)

private def plain (a : Int) (b : Bool) := if b then 0 else a.natAbs
private def flag (b : Bool) := if b then 1 else 0

private def cost (F a b c d : Nat) := a*b+(F+1)*(c*b+d*a+c*d)

private theorem boundPoint (F : Nat) (x y : Int) (e f : Bool) :
    wt F (x*y) ≤ cost F (plain x e) (plain y f) (flag e) (flag f) := by
  have le : ∀ a : Int, wt F a≤F+1 := fun _ => Nat.min_le_left _ _
  have unit (a : Int) (nz : a≠0) : F+1 ≤ (F+1)*a.natAbs :=
    Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr nz)
  cases e <;> cases f
  · simp [plain,flag,cost,wt,Int.natAbs_mul]
    exact Nat.min_le_right _ _
  · by_cases h : x=0
    · simp [h,wt]
    · simpa only [plain,flag,cost,Bool.false_eq_true,if_true,if_false,Nat.one_mul,
        Nat.zero_mul,Nat.mul_zero,Nat.add_zero,Nat.zero_add] using
        Nat.le_trans (le (x*y)) (unit x h)
  · by_cases h : y=0
    · simp [h,wt]
    · simpa only [plain,flag,cost,Bool.false_eq_true,if_true,if_false,Nat.one_mul,
        Nat.zero_mul,Nat.mul_zero,Nat.add_zero,Nat.zero_add] using
        Nat.le_trans (le (x*y)) (unit y h)
  · simpa [plain,flag,cost] using le (x*y)

private theorem sumRight (n F a c : Nat) (b d : Nat → Nat) :
    total n (fun i => cost F a (b i) c (d i)) =
      cost F a (total n b) c (total n d) := by
  simp only [cost,totalAdd,totalMul,totalMulR]

private theorem sumLeft (n F : Nat) (a : Nat → Nat) (b : Nat) (c : Nat → Nat) (d : Nat) :
    total n (fun i => cost F (a i) b (c i) d) =
      cost F (total n a) b (total n c) d := by
  simp only [cost,totalAdd,totalMul,totalMulR]

theorem single (x : Seq) (F n rx ex : Nat) (hx : Budget x n rx ex) :
    ((List.range n).map (fun i => wt F (d2 x i))).sum ≤ rx+(F+1)*ex := by
  obtain ⟨b,norm,num⟩ := hx
  let a := fun i => plain (d2 x i) (b i)
  let c := fun i => flag (b i)
  have le (i : Nat) : wt F (d2 x i) ≤ a i + (F+1)*c i := by
    unfold a c plain flag wt
    cases b i
    · simpa using Nat.min_le_right (F+1) (d2 x i).natAbs
    · simpa using Nat.min_le_left (F+1) (d2 x i).natAbs
  apply Nat.le_trans (totalLe n _ _ le)
  rw [totalAdd,totalMul]
  exact Nat.add_le_add norm (Nat.mul_le_mul_left _ num)

/-- Capping after convolution handles arbitrary cancellations, endpoint
    values and coincident events. No unbounded term is charged twice. -/
theorem convolved (x y : Seq) (F n rx ry ex ey : Nat)
    (hx : Budget x n rx ex) (hy : Budget y n ry ey) :
    ((List.range n).map (fun i => wt F (d4 (conv x y) i))).sum ≤
      rx*ry+(F+1)*(ex*ry+ey*rx+ex*ey) := by
  obtain ⟨e,hx,he⟩ := hx
  obtain ⟨f,hy,hf⟩ := hy
  let a := fun i => plain (d2 x i) (e i)
  let b := fun i => plain (d2 y i) (f i)
  let c := fun i => flag (e i)
  let d := fun i => flag (f i)
  rw [d4_conv]
  apply Nat.le_trans (rectangle F n (d2 x) (d2 y))
  have row (i : Nat) :
      total n (fun j => wt F (d2 x i*d2 y j)) ≤ cost F (a i) (total n b) (c i) (total n d) := by
    rw [←sumRight]
    exact totalLe _ _ _ (fun j => boundPoint F _ _ (e i) (f j))
  apply Nat.le_trans (totalLe n _ _ row)
  rw [sumLeft]
  exact Nat.add_le_add (Nat.mul_le_mul hx hy)
    (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul he hy)
      (Nat.mul_le_mul hf hx)) (Nat.mul_le_mul he hf)))

#print axioms subadditive
#print axioms single
#print axioms convolved
end EventMass
