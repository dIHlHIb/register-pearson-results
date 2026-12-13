import SparseReadout

/-! Bounds for the contribution of events omitted from an inverse fourth
difference. A block includes its left endpoint and excludes its right
endpoint. Repeated events at the same position are allowed. -/
namespace SplineTail
open SparseReadout CorrelationKernel

abbrev Event := Nat × Int

def sum6 (k : Nat) (es : List Event) : Int :=
  (es.map (fun e => e.2*cubic (k-e.1))).sum

private theorem cubicAbs (t : Nat) :
    (cubic t).natAbs=(t+1)*(t+2)*(t+3) := by
  rw [show cubic t=(((t+1)*(t+2)*(t+3):Nat):Int) by simp [cubic]]
  rfl

private theorem inclusiveKernel (t h : Nat) (age : t<h) :
    (cubic t).natAbs ≤ 6*h^3 := by
  rw [cubicAbs]
  have bound := Nat.mul_le_mul (Nat.mul_le_mul (show t+1≤h by omega)
    (show t+2≤2*h by omega)) (show t+3≤3*h by omega)
  calc
    _ ≤ (h*(2*h))*(3*h) := bound
    _ = 6*h^3 := by rw [Nat.pow_succ,Nat.pow_two]; change _=(2*3)*_; ac_rfl

private theorem strictKernel (t h : Nat) (age : t+2≤h) :
    (cubic t).natAbs ≤ h^3-h := by
  cases h with
  | zero => omega
  | succ p =>
    rw [cubicAbs]
    have bound := Nat.mul_le_mul (Nat.mul_le_mul (show t+1≤p by omega)
      (show t+2≤p+1 by omega)) (show t+3≤p+2 by omega)
    have id : p*(p+1)*(p+2)+(p+1)=(p+1)^3 := by
      simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_add,Nat.add_mul,
        Nat.mul_one,Nat.one_mul]
      simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
      simp only [← Nat.mul_assoc]
      omega
    omega

private theorem collect (k cap : Nat) (es : List Event)
    (each : ∀ e ∈ es, (e.2*cubic (k-e.1)).natAbs ≤ cap) :
    (sum6 k es).natAbs ≤ es.length*cap := by
  induction es with
  | nil => simp [sum6]
  | cons e es ih =>
    have head := each e (by simp)
    have rest := ih (fun z hz => each z (by simp [hz]))
    have both := Int.natAbs_add_le (e.2*cubic (k-e.1)) (sum6 k es)
    change (e.2*cubic (k-e.1) + sum6 k es).natAbs ≤ (es.length+1)*cap
    rw [Nat.succ_mul]
    omega

/-- Omitting even the block's first event costs at most 24 z h³ in
six-scaled units, where z counts elementary signed events with multiplicity. -/
theorem inclusiveTail (L k h : Nat) (es : List Event) (stop : k<L+h)
    (loc : ∀ e ∈ es, L≤e.1 ∧ e.1≤k ∧ e.2.natAbs≤4) :
    (sum6 k es).natAbs≤24*es.length*h^3 := by
  have bound := collect k (4*(6*h^3)) es (by
    intro e he
    obtain ⟨lo,_,size⟩ := loc e he
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul size (inclusiveKernel _ h (by omega)))
  calc _ ≤ es.length*(4*(6*h^3)) := bound
       _ = _ := by change _ = (4*6)*es.length*_; ac_rfl

/-- Retaining the block's first position improves the bound to
4 z (h³−h) in six-scaled units and makes singleton blocks exact. -/
theorem strictTail (L k h : Nat) (es : List Event) (stop : k<L+h)
    (loc : ∀ e ∈ es, L<e.1 ∧ e.1≤k ∧ e.2.natAbs≤4) :
    (sum6 k es).natAbs≤4*es.length*(h^3-h) := by
  have bound := collect k (4*(h^3-h)) es (by
    intro e he
    obtain ⟨lo,hi,size⟩ := loc e he
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul size (strictKernel _ h (by omega)))
  calc _ ≤ es.length*(4*(h^3-h)) := bound
       _ = _ := by ac_rfl

/-- Aggregate signed event weight at one location. -/
def atPos (es : List Event) (u : Nat) : Int :=
  (es.map (fun e => if e.1=u then e.2 else 0)).sum

/-- The scaled readout that retains all events up to and including L. -/
def through (f : Seq) (L k : Nat) : Int :=
  ((List.range (k+1)).map (fun u =>
    if u≤L then d4 f u*cubic (k-u) else 0)).sum

private theorem addSum (us : List Nat) (f g : Nat → Int) :
    (us.map (fun u => f u+g u)).sum=(us.map f).sum+(us.map g).sum := by
  induction us with
  | nil => simp
  | cons u us ih => simp only [List.map_cons,List.sum_cons,ih]; omega

private theorem delta (p N : Nat) (K : Nat → Int) (v : Int) :
    ((List.range N).map (fun u => (if p=u then v else 0)*K u)).sum =
    if p<N then v*K p else 0 := by
  have snoc (xs : List Int) (a : Int) : (xs++[a]).sum=xs.sum+a := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp [ih,Int.add_assoc]
  induction N with
  | zero => simp
  | succ N ih =>
    simp only [List.range_succ,List.map_append,List.map_cons,List.map_nil,snoc,ih]
    by_cases eq : p=N
    · subst p; simp
    · by_cases lt : p<N <;> simp [eq,lt,show (p<N+1) ↔ p<N by omega]

private theorem regroup (k : Nat) (es : List Event) (loc : ∀ e ∈ es, e.1≤k) :
    ((List.range (k+1)).map (fun u => atPos es u*cubic (k-u))).sum = sum6 k es := by
  induction es with
  | nil =>
    have zeros (xs : List Nat) : (xs.map (fun _ => (0:Int))).sum=0 := by
      induction xs with
      | nil => rfl
      | cons u us ih => simp [ih]
    simp [atPos,sum6,zeros]
  | cons e es ih =>
    have hi := loc e (by simp)
    have rest := ih (fun t ht => loc t (by simp [ht]))
    have next (u : Nat) : atPos (e::es) u=(if e.1=u then e.2 else 0)+atPos es u := rfl
    simp only [next,Int.add_mul,addSum,delta,if_pos (show e.1<k+1 by omega),rest]
    rfl

private theorem absent (es : List Event) (u : Nat) (off : ∀ e ∈ es, e.1≠u) :
    atPos es u=0 := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have no := off e (by simp)
    have rest := ih (fun t ht => off t (by simp [ht]))
    change (if e.1=u then e.2 else 0)+atPos es u=0
    simp [no,rest]

/-- Positions may have any number of colliding elementary events. Only the
sum of their signed weights at each omitted index must match the true fourth
difference at that index. -/
theorem reconstructionError (f : Seq) (L k : Nat) (es : List Event)
    (loc : ∀ e ∈ es, L<e.1 ∧ e.1≤k)
    (coeff : ∀ u, L<u → u≤k → atPos es u=d4 f u) :
    6*f k-through f L k=sum6 k es := by
  let early := fun u => if u≤L then d4 f u*cubic (k-u) else 0
  let tail := fun u => atPos es u*cubic (k-u)
  have matchPoint (u : Nat) (hu : u ∈ List.range (k+1)) :
      d4 f u*cubic (k-u)=early u+tail u := by
    have inside := List.mem_range.mp hu
    by_cases old : u≤L
    · have zero := absent es u (fun e he => by have := (loc e he).1; omega)
      simp [early,tail,old,zero]
    · simp [early,tail,old,coeff u (by omega) (by omega)]
  have equal := List.map_congr_left (l:=List.range (k+1)) matchPoint
  have reconstructed := reconstruct f k
  rw [equal,addSum] at reconstructed
  change 6*f k=through f L k+((List.range (k+1)).map (fun u => atPos es u*cubic (k-u))).sum
    at reconstructed
  rw [regroup _ _ (fun e he => (loc e he).2)] at reconstructed
  omega

theorem convolutionError (f g : Seq) (L k h : Nat) (es : List Event) (stop : k<L+h)
    (loc : ∀ e ∈ es, L<e.1 ∧ e.1≤k ∧ e.2.natAbs≤4)
    (coeff : ∀ u, L<u → u≤k → atPos es u=conv (d2 f) (d2 g) u) :
    (6*conv f g k-through (conv f g) L k).natAbs≤4*es.length*(h^3-h) := by
  rw [reconstructionError (conv f g) L k es (fun e he => ⟨(loc e he).1,(loc e he).2.1⟩)
    (fun u hl hu => by rw [d4_conv]; exact coeff u hl hu)]
  exact strictTail L k h es stop loc

#print axioms inclusiveTail
#print axioms strictTail
#print axioms reconstructionError
#print axioms convolutionError
end SplineTail
