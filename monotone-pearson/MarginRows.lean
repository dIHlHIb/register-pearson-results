import EventMass
import BlockError

/-! For bounded increments each internal change of slope costs at most two.
A break in an arbitrary segmentation can affect two consecutive differences.
Only the first two and first two post-signal samples can be exceptional. -/
namespace MarginRows
open EventMass CorrelationKernel

def Steps (x : Seq) (N : Nat) : Prop :=
  ∀ i, i+1<N → 3≤x (i+1)-x i ∧ x (i+1)-x i≤5

def Knots (x : Seq) (N : Nat) : Nat :=
  ((List.range N).map (fun i => if 2≤i ∧ d2 x i ≠ 0 then 1 else 0)).sum

def Segments (x : Seq) (N r : Nat) : Prop :=
  ∃ cuts : List Nat, cuts.length≤r ∧ ∀ i, 2≤i → i<N → d2 x i ≠ 0 → i∈cuts ∨ i-1∈cuts

variable {x : Seq} {N n r : Nat}

theorem Steps.steep (steps : Steps x N) : BlockError.steep N x :=
  fun i hi => (steps i hi).1

private theorem sumLe (l : List Nat) (f g : Nat → Nat) (h : ∀ i, f i≤g i) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (h _) ih

private theorem sumAdd (l : List Nat) (f g : Nat → Nat) :
    (l.map (fun i => f i + g i)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    omega

private theorem snoc (l : List Nat) (x : Nat) : (l++[x]).sum=l.sum+x := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih,Nat.add_assoc]

private theorem zeros (l : List Nat) : (l.map (fun _ => (0:Nat))).sum=0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

private theorem pulse (n j k : Nat) :
    ((List.range n).map (fun i => if i=j then k else 0)).sum =
      if j<n then k else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.map_cons,List.map_nil,snoc,ih]
    by_cases h : n=j
    · subst j; simp
    · simp only [if_neg h,
        Nat.add_zero,show j<n+1 ↔ j<n by omega]

theorem charge (n k : Nat) (l : List Nat) (f : Nat → Nat)
    (size : ∀ i, f i≤k) (supp : ∀ i, f i≠0 → i∈l) :
    ((List.range n).map f).sum ≤ k*l.length := by
  induction l generalizing f with
  | nil =>
    have eq : f=fun _ => 0 := by
      funext i
      apply Classical.byContradiction
      intro neq
      exact List.not_mem_nil (supp i neq)
    simp [eq,zeros]
  | cons j l ih =>
    let p := fun i : Nat => if i=j then k else 0
    let rest := fun i => if i=j then 0 else f i
    have tail := ih rest (by
      intro i
      unfold rest
      split
      · omega
      · exact size i) (by
      intro i nz
      by_cases h : i=j
      · simp [rest,h] at nz
      · have := supp i (by simpa only [rest,if_neg h] using nz)
        exact (List.mem_cons.mp this).resolve_left h)
    have le (i : Nat) : f i≤p i + rest i := by
      by_cases h : i=j <;> simp [p,rest,h,size]
    apply Nat.le_trans (sumLe _ _ _ le)
    rw [sumAdd,List.length_cons,Nat.mul_succ]
    unfold p
    rw [pulse]
    split <;> omega

theorem Segments.cover (shape : Segments x N r) :
    ∃ l : List Nat, l.length≤2*r ∧ ∀ i, 2≤i → i<N → d2 x i≠0 → i∈l := by
  obtain ⟨cuts,lim,has⟩ := shape
  refine ⟨cuts ++ cuts.map (·+1),by simp only [List.length_append,List.length_map]; omega,?_⟩
  intro i low hi change
  rcases has i low hi change with yes|prev
  · exact List.mem_append.mpr (Or.inl yes)
  · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨i-1,prev,by omega⟩))

theorem Segments.knots (shape : Segments x N r) : Knots x N≤2*r := by
  obtain ⟨l,lim,has⟩ := shape.cover
  let f := fun i => if 2≤i ∧ i<N ∧ d2 x i≠0 then 1 else 0
  have eq : Knots x N = ((List.range N).map f).sum := by
    unfold Knots
    congr 1
    apply List.map_congr_left
    intro i mem
    simp [f,List.mem_range.mp mem]
  rw [eq]
  apply Nat.le_trans (charge N 1 l f (by intro i; unfold f; split <;> omega) ?_)
  · omega
  · intro i nz
    unfold f at nz
    split at nz
    · rename_i h
      exact has i h.1 h.2.1 h.2.2
    · contradiction

private theorem second (x : Seq) (i : Nat) :
    d2 x (i+2) = (x (i+2)-x (i+1))-(x (i+1)-x i) := rfl

theorem Steps.bounded (steps : Steps x N) (i : Nat) (lo : 2≤i) (hi : i<N) :
    (d2 x i).natAbs≤2 := by
  have a := steps (i-2) (by omega)
  have b := steps (i-2+1) (by omega)
  rw [show i-2+1+1=i-2+2 by omega] at b
  rw [show i=i-2+2 by omega,second]
  omega

theorem tailZero (zero : ∀ i, N≤i → x i=0) (i : Nat) (lower : N+2≤i) :
    d2 x i=0 := by
  rw [show i=i-2+2 by omega,second,zero _ (by omega),zero _ (by omega),zero _ (by omega)]
  rfl

theorem inputProfile (tail : ∀ i, N+2≤i → i<n → d2 x i=0)
    (bound : ∀ i, 2≤i → i<N → (d2 x i).natAbs≤2)
    (shape : Segments x N r) : Budget x n (4*r) 4 := by
  obtain ⟨l,lim,has⟩ := shape.cover
  let exceptional := [0,1,N,N+1]
  let b := fun i => decide (i∈exceptional)
  let f := fun i => if b i then 0 else if i<n then (d2 x i).natAbs else 0
  have inner (i : Nat) (nz : f i≠0) : 2≤i ∧ i<N ∧ d2 x i≠0 := by
    have no : i∉exceptional := by
      intro yes
      simp [f,b,yes] at nz
    have changed : d2 x i≠0 := by
      intro eq
      simp [f,eq] at nz
    simp [exceptional] at no
    refine ⟨by omega,?_,changed⟩
    apply Nat.lt_of_not_ge
    intro late
    have lt : i<n := by
      apply Nat.lt_of_not_ge
      intro big
      simp [f,show ¬i<n by omega] at nz
    exact changed (tail i (by omega) lt)
  refine ⟨b,?_,?_⟩
  · have equal : ((List.range n).map (fun i => if b i then 0 else (d2 x i).natAbs)) =
        ((List.range n).map f) := by
      apply List.map_congr_left
      intro i mem
      simp [f,List.mem_range.mp mem]
    rw [equal]
    have limit (i : Nat) : f i≤2 := by
      by_cases nil : f i=0
      · omega
      obtain ⟨lo,hi,_⟩ := inner i nil
      have top := bound i lo hi
      unfold f
      split
      · omega
      · split <;> omega
    have support (i : Nat) (nz : f i≠0) : i∈l := by
      obtain ⟨lo,hi,change⟩ := inner i nz
      exact has i lo hi change
    exact Nat.le_trans (charge n 2 l f limit support) (by omega)
  · have cover (i : Nat) (h : (if b i then 1 else 0 : Nat)≠0) : i∈exceptional := by
      simpa [b] using h
    exact charge n 1 exceptional _ (by intro i; split <;> omega) cover

/-- A single extra sample can be arbitrary because it is exceptional. -/
theorem inputFinite (steps : Steps x N) (shape : Segments x N r) :
    Budget x (N+1) (4*r) 4 :=
  inputProfile (fun i lo hi => by omega) steps.bounded shape

theorem inputAny (zero : ∀ i, N≤i → x i=0) (steps : Steps x N)
    (shape : Segments x N r) : Budget x n (4*r) 4 :=
  inputProfile (fun i lo _ => tailZero zero i lo) steps.bounded shape

/-- Extend by any number of zero samples past the last data point. -/
theorem input (hn : N≤n) (zero : ∀ i, N≤i → x i=0) (steps : Steps x N)
    (shape : Segments x N r) : Budget x n (4*r) 4 := by
  obtain ⟨extra,rfl⟩ := Nat.exists_eq_add_of_le hn
  exact inputAny (n:=N+extra) zero steps shape

#print axioms Segments.knots
#print axioms input
#print axioms inputFinite
end MarginRows
