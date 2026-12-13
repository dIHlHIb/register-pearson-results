import Std

/-! Count the bins where the cubic error test calls for exact prefix
    moments. Masses may be recomputed independently on each level. -/
namespace BucketCost

def count (W G h : Nat) (m : List Nat) : Nat :=
  (m.filter (fun z => decide (8*G*z*(h*(h-1)*(h-2))>6*W^3))).length

private theorem bill (W G h : Nat) (m : List Nat) :
    6*W^3*count W G h m≤8*G*m.sum*(h*(h-1)*(h-2)) := by
  unfold count
  induction m with
  | nil => simp
  | cons z zs ih =>
    rw [List.sum_cons,List.filter_cons,Nat.mul_add,Nat.add_mul]
    split
    · rename_i yes
      have paid := Nat.le_of_lt (of_decide_eq_true yes)
      rw [List.length_cons,Nat.mul_succ]
      omega
    · omega

private theorem cubic (h : Nat) : h*(h-1)*(h-2)≤(h-1)^3 := by
  rcases h with _|h
  · decide
  rcases h with _|h
  · decide
  rw [show h+1+1-2=h by omega,show h+1+1-1=h+1 by omega,Nat.pow_succ,Nat.pow_two]
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul]
  omega

private theorem fit {h W B : Nat} (width : h≤(W+B-1)/B) :
    B*(h-1)≤W := by
  have le := Nat.le_trans (Nat.mul_le_mul_left B width) (Nat.mul_div_le _ _)
  rw [Nat.mul_sub,Nat.mul_one]
  omega

theorem scaled {W R G B h j : Nat} {m : List Nat}
    (wp : 0<W) (bp : 0<B) (target : R^3*G≤B^4)
    (width : B*(2^j*(h-1))≤W) (mass : m.sum≤32*R^2) :
    6*(8^j*(R*count W G h m))≤256*B := by
  have rate := Nat.pow_le_pow_left width 3
  rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul,Nat.mul_comm j 3,Nat.pow_mul] at rate
  have capped := Nat.mul_le_mul (Nat.mul_le_mul_left (8*G) mass) (cubic h)
  have total := Nat.le_trans (bill W G h m) capped
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.pow_pos (n:=3) wp) (Nat.pow_pos (n:=3) bp))
  calc
    _ = (6*W^3*count W G h m)*(8^j*R*B^3) := by ac_rfl
    _ ≤ (8*G*(32*R^2)*(h-1)^3)*(8^j*R*B^3) := Nat.mul_le_mul_right _ total
    _ = 256*(R^3*G)*(B^3*(8^j*(h-1)^3)) := by
      rw [show R^3=R^2*R from Nat.pow_succ R 2]
      change _ = (8*32)*(R^2*R*G)*(B^3*(8^j*(h-1)^3))
      ac_rfl
    _ ≤ 256*B^4*W^3 := Nat.mul_le_mul (Nat.mul_le_mul_left _ target) rate
    _ = _ := by rw [show B^4=B^3*B from Nat.pow_succ B 3]; ac_rfl

theorem layer {W R G B h : Nat} {m : List Nat} (wp : 0<W) (_rp : 0<R)
    (_gp : 0<G) (bp : 0<B) (target : R^3*G≤B^4)
    (width : h≤(W+B-1)/B) (mass : m.sum≤32*R^2) :
    R*count W G h m≤43*B := by
  have := scaled (j:=0) wp bp target (by simpa using fit width) mass
  simp only [Nat.pow_zero,Nat.one_mul] at this
  omega

theorem fifth {R G B U : Nat} (_rp : 0<R) (_up : 0<U)
    (gap : G≤U^5) (minimal : (B-1)^4<R^3*G) : min (R^2) B≤R*U := by
  by_cases low : R≤U
  · apply Nat.le_trans (Nat.min_le_left _ _)
    rw [Nat.pow_two]
    exact Nat.mul_le_mul_left _ low
  · apply Nat.le_trans (Nat.min_le_right _ _)
    apply Nat.le_of_not_gt
    intro big
    have impossible : R^3*G≤(B-1)^4 := by
      calc
        _ ≤ R^3*U^5 := Nat.mul_le_mul_left _ gap
        _ = R^3*(U^4*U) := by rw [Nat.pow_succ U 4]
        _ ≤ R^3*(U^4*R) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
        _ = (R*U)^4 := by rw [Nat.mul_pow,Nat.pow_succ R 3]; ac_rfl
        _ ≤ (B-1)^4 := Nat.pow_le_pow_left (by omega) _
    omega

theorem shrink (h : Nat → Nat)
    (halve : ∀ i, h (i+1)≤(h i+1)/2) (j : Nat) :
    2^j*(h j-1)≤h 0-1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have := halve j
    rw [Nat.pow_succ,Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) ih

private theorem geometric (c : Nat → Nat) (R B : Nat)
    (level : ∀ j, 6*(8^j*(R*c j))≤256*B) (n j : Nat) :
    42*(8^j*(R*((List.range n).map (fun i => c (j+i))).sum))≤2048*B := by
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
    have prev := ih (j+1)
    rw [Nat.pow_succ, Nat.mul_assoc (8^j) 8, Nat.mul_left_comm (8^j) 8] at prev
    rw [List.range_succ_eq_map,List.map_cons,List.sum_cons,List.map_map]
    have shift : (fun i => c (j+i)) ∘ Nat.succ = (fun i => c (j+1+i)) := by
      funext i
      simp only [Function.comp_def,show j+i.succ=j+1+i by omega]
    rw [shift,Nat.add_zero,Nat.mul_add R,Nat.mul_add (8^j)]
    have := level j
    omega

/-- The lists need not refine each other. Recomputing capped masses after
    every split is allowed as long as each individual level meets its cap. -/
theorem allLayers {W R G B : Nat} (h : Nat → Nat) (m : Nat → List Nat) (n : Nat)
    (wp : 0<W) (bp : 0<B) (target : R^3*G≤B^4)
    (start : h 0≤(W+B-1)/B) (halve : ∀ i, h (i+1)≤(h i+1)/2)
    (mass : ∀ j, (m j).sum≤32*R^2) :
    R*((List.range n).map (fun j => count W G (h j) (m j))).sum≤49*B := by
  let c := fun j => count W G (h j) (m j)
  have level (j : Nat) : 6*(8^j*(R*c j))≤256*B := by
    apply scaled wp bp target _ (mass j)
    exact Nat.le_trans (Nat.mul_le_mul_left B (shrink h halve j)) (fit start)
  have := geometric c R B level n 0
  simp only [Nat.zero_add,Nat.pow_zero,Nat.one_mul] at this
  change 42*(R*((List.range n).map c).sum)≤2048*B at this
  change R*((List.range n).map c).sum≤49*B
  omega

/-- Each pair stores the actual bin width and its mass. -/
def actualCount (W G : Nat) (bins : List (Nat × Nat)) :=
  (bins.filter (fun p => decide (8*G*p.2*(p.1*(p.1-1)*(p.1-2))>6*W^3))).length

theorem dominant (W G h : Nat) (bins : List (Nat × Nat))
    (inside : ∀ p∈bins, p.1≤h) :
    actualCount W G bins≤count W G h (bins.map Prod.snd) := by
  unfold actualCount count
  induction bins with
  | nil => simp
  | cons p ps ih =>
    have cap := inside p (by simp)
    have tail := ih (fun q hq => inside q (by simp [hq]))
    have le : 8*G*p.2*(p.1*(p.1-1)*(p.1-2))≤8*G*p.2*(h*(h-1)*(h-2)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul cap (by omega)) (by omega))
    rw [List.filter_cons,List.map_cons,List.filter_cons]
    simp only [decide_eq_true_eq]
    split <;> split <;> (try simp only [List.length_cons]) <;> omega

theorem work {W R G B U : Nat} (h : Nat → Nat)
    (bins : Nat → List (Nat × Nat)) (n : Nat)
    (wp : 0<W) (rp : 0<R) (bp : 0<B) (up : 0<U)
    (target : R^3*G≤B^4) (gap : G≤U^5) (minimal : (B-1)^4<R^3*G)
    (start : h 0≤(W+B-1)/B) (halve : ∀ i, h (i+1)≤(h i+1)/2)
    (inside : ∀ j, ∀ p∈bins j, p.1≤h j)
    (mass : ∀ j, ((bins j).map Prod.snd).sum≤32*R^2) :
    min (R^2) (B+R*((List.range n).map (fun j => actualCount W G (bins j))).sum)≤50*(R*U) := by
  let m := fun j => (bins j).map Prod.snd
  have budget := allLayers h m n wp bp target start halve mass
  have le (xs : List Nat) : (xs.map (fun j => actualCount W G (bins j))).sum≤
      (xs.map (fun j => count W G (h j) (m j))).sum := by
    induction xs with
    | nil => simp
    | cons j js ih =>
      rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
      exact Nat.add_le_add (dominant W G (h j) (bins j) (inside j)) ih
  have := Nat.mul_le_mul_left R (le (List.range n))
  have := fifth rp up gap minimal
  omega

#print axioms work
#print axioms dominant
#print axioms shrink
#print axioms allLayers
#print axioms scaled
#print axioms layer
#print axioms fifth
end BucketCost
