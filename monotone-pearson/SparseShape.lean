import WindowBasis

/-! Bounds on the number of changes of slope on the entire nonnegative
sample axis, independent of the magnitudes of positions and heights. -/
namespace Placed

def Sparse (k : Nat) (f : Wave) : Prop :=
  ∃ xs : List Nat, xs.length ≤ k ∧ ∀ i : Nat, i ∉ xs →
    f (i+2) - f (i+1) = f (i+1) - f i

private theorem sparseWeaken {a b : Nat} {f : Wave} (h : Sparse a f)
    (le : a ≤ b) : Sparse b f := by
  obtain ⟨xs, bound, ok⟩ := h
  exact ⟨xs, Nat.le_trans bound le, ok⟩

private theorem sparseAffine (s b : Int) : Sparse 0 (fun i => s*(i:Int)+b) := by
  refine ⟨[], by decide, ?_⟩
  intro i _
  simp only [Int.natCast_add, Int.natCast_one, Int.mul_add, Int.mul_one]
  omega

private theorem sparseZero : Sparse 0 (fun _ => 0) := by
  refine ⟨[], by decide, ?_⟩
  intro _ _
  rfl

theorem sparsePlus {a b : Nat} {f g : Wave} (hf : Sparse a f) (hg : Sparse b g) :
    Sparse (a+b) (plus f g) := by
  obtain ⟨xs, hx, fx⟩ := hf
  obtain ⟨ys, hy, gy⟩ := hg
  refine ⟨xs++ys, by simp; omega, ?_⟩
  intro i hi
  simp only [List.mem_append, not_or] at hi
  have := fx i hi.1
  have := gy i hi.2
  unfold plus
  omega

private theorem sparseNeg {a : Nat} {f : Wave} (hf : Sparse a f) :
    Sparse a (neg f) := by
  obtain ⟨xs, hx, fx⟩ := hf
  refine ⟨xs,hx,?_⟩
  intro i hi
  have := fx i hi
  unfold neg
  omega

/-- Only triples straddling the cut need extra exceptions. -/
theorem sparseJoin (n : Nat) {a b : Nat} {f g : Wave}
    (hf : Sparse a f) (hg : Sparse b g) : Sparse (a+b+2) (TentPacket.join n f g) := by
  obtain ⟨xs, hx, fx⟩ := hf
  obtain ⟨ys, hy, gy⟩ := hg
  refine ⟨(n-1)::(n-2)::(xs ++ ys.map (n+·)), by simp; omega, ?_⟩
  intro i hi
  have left : i ∉ xs := by
    intro mem
    exact hi (by simp [mem])
  have cut₁ : i ≠ n-1 := by intro eq; exact hi (by simp [eq])
  have cut₂ : i ≠ n-2 := by intro eq; exact hi (by simp [eq])
  by_cases h : i < n
  · simpa [TentPacket.join,h,show i+1<n by omega,show i+2<n by omega] using fx i left
  · have right : i-n ∉ ys := by
      intro mem
      have shifted : i ∈ ys.map (n+·) :=
        List.mem_map.mpr ⟨i-n, mem, by omega⟩
      exact hi (by simp [shifted])
    simpa [TentPacket.join,h,show ¬i+1<n by omega,show ¬i+2<n by omega,
      show i+1-n=(i-n)+1 by omega,show i+2-n=(i-n)+2 by omega] using gy (i-n) right

theorem sparsePut (o : Nat) {a : Nat} {f : Wave} (hf : Sparse a f) :
    Sparse (a+2) (put o f) := by
  simpa only [Nat.zero_add] using sparseJoin o sparseZero hf

theorem sparseTent (h : Nat) : Sparse 4 (TentPacket.tent h) := by
  have up : Sparse 0 (fun i => (i:Int)) := by simpa using sparseAffine 1 0
  have down : Sparse 0 (fun i => (h:Int)-(i:Int)) := by
    simpa [Int.sub_eq_add_neg,Int.add_comm] using sparseAffine (-1) (h:Int)
  exact sparseJoin h up (sparseJoin h down sparseZero)

theorem sparsePacket (h : Nat) : Sparse 22 (TentPacket.packet h) := by
  have t := sparseTent h
  have nt := sparseNeg t
  exact sparseJoin (2*h) t (sparseJoin (2*h) nt (sparseJoin (2*h) nt t))

theorem sparseWave (xs : List Bool) : Sparse (8*xs.length) (PacketOverlap.wave xs) := by
  refine ⟨List.range (8*xs.length), by simp, ?_⟩
  intro i hi
  simp only [List.mem_range, Nat.not_lt] at hi
  simp [PacketOverlap.outside xs i hi,PacketOverlap.outside xs (i+1) (by omega),
    PacketOverlap.outside xs (i+2) (by omega)]

theorem sparsePad (hs : List Nat) : Sparse (24*hs.length) (pad hs) := by
  induction hs with
  | nil => exact sparseZero
  | cons h hs ih =>
    apply sparseWeaken (sparsePlus (sparsePacket h) (sparsePut (8*h) ih))
    simp [Nat.mul_succ]
    omega

theorem sparseRow (o m d : Nat) (xs : List Bool) (sign : Bool) :
    Sparse (26*(xs.length+1)) (row o m d xs sign) := by
  have data : Sparse (8*xs.length)
      (if sign then neg (PacketOverlap.wave xs) else PacketOverlap.wave xs) := by
    cases sign
    · exact sparseWave xs
    · exact sparseNeg (sparseWave xs)
  apply sparseWeaken (sparsePlus (sparsePut o (sparsePacket (16*d)))
    (sparsePut (o+4*span m d) data))
  omega

theorem sparseMix {α : Type} (xs : List α) (F : α → Wave) (k : Nat)
    (each : ∀ a ∈ xs, Sparse k (F a)) : Sparse (xs.length*k) (mix xs F) := by
  induction xs with
  | nil => simpa [mix] using sparseZero
  | cons a xs ih =>
    have first := each a (by simp)
    have rest := ih (fun b hb => each b (by simp [hb]))
    simpa [mix,plus,Nat.succ_mul,Nat.add_comm] using sparsePlus first rest

theorem sparseSignals {m d : Nat} (A B : Rows m d) (hs : List Nat) :
    Sparse (m*(26*(d+1))) (fun i : Nat => text A i) ∧
    Sparse (m*(26*(d+1))+26*hs.length+26) (fun i : Nat => pattern B hs i) := by
  have a : Sparse (m*(26*(d+1))) (topWave A 0) := by
    unfold topWave
    have h := sparseMix (List.finRange m) (red A 0) (26*(d+1)) (by
      intro j _
      simpa only [A.len] using sparseRow (left m d 0 j) m d (A.bits j) false)
    simpa only [List.length_finRange] using h
  have b : Sparse (m*(26*(d+1))) (bottomWave B) := by
    unfold bottomWave
    have h := sparseMix (List.finRange m) (blue B) (26*(d+1)) (by
      intro j _
      simpa only [B.len] using sparseRow (right m d j) m d (B.bits j) true)
    simpa only [List.length_finRange] using h
  have w := sparsePlus b (sparsePut (12*span m d) (sparsePad hs))
  constructor
  · simpa [plus,text,ext] using sparsePlus (sparseAffine 4 1) a
  · have hd := sparseWeaken (sparsePlus (sparseAffine 4 1) w)
        (b := m*(26*(d+1))+26*hs.length+26) (by omega)
    simpa [plus,pattern,ext,whole] using hd

#print axioms sparsePacket
#print axioms sparseWave
#print axioms sparsePad
#print axioms sparsePut
#print axioms sparseRow
#print axioms sparseMix
#print axioms sparseSignals
end Placed
