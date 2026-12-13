import SampleProjection

/-! Boolean products and all-pairs Hamming balls with fixed Pearson threshold. -/
namespace Placed
open Combined
variable {m d : Nat}

theorem centers (m d H : Nat) (mp : 0<m) (dp : 0<d) (small : H≤d) :
    ∃ hs : List Nat, hs.length≤(width m (10*d)).log2+21856 ∧
      ∀ (A B : Rows m d) (p : Alignments.Pair m m),
        (test (width m (10*d)) (center (10*d) p) (text (expand false A))
          (pattern (expand true B) hs) ↔ OVGate.hits (both A B p)≤H) := by
  obtain ⟨hs,_,_,size,ok⟩ := independent m d H mp dp small
  refine ⟨hs,size,?_⟩
  intro A B p
  have pos : 0<step (10*d) := by unfold step; omega
  rw [ok A B (center (10*d) p) (Nat.le_of_lt (Alignments.offset_lt pos p))]
  constructor
  · rintro ⟨q,eq,h⟩
    have : p=q := Alignments.offset_injective pos eq
    subst q; exact h
  · exact fun h => ⟨p,rfl,h⟩

/-- The second matrix is supplied by columns. A missing match marks a true bit. -/
theorem booleanProduct (m d : Nat) (mp : 0<m) (dp : 0<d) :
    ∃ hs : List Nat, ∀ (A B : Rows m d) (i j : Fin m),
      (¬test (width m (10*d)) (center (10*d) (i,j)) (text (expand false A))
        (pattern (expand true B) hs) ↔
        ∃ z ∈ (A.bits i).zip (B.bits j), z.1=true ∧ z.2=true) := by
  obtain ⟨hs,_,ok⟩ := centers m d 0 mp dp (Nat.zero_le _)
  refine ⟨hs,?_⟩
  intro A B i j
  rw [ok]
  change ¬OVGate.hits (both A B (i,j))≤0 ↔ ∃ z ∈ both A B (i,j), _
  simp only [Nat.le_zero_eq,OVGate.orth]
  exact Classical.not_forall.trans (by simp)

def duo (s : Bool) (x : Bool) : List Bool := if s then [!x,x] else [x,!x]
def splitBits (s : Bool) (A : Rows m d) : Rows m (2*d) where
  bits i := (A.bits i).flatMap (duo s)
  len i := by
    have size (xs : List Bool) : (xs.flatMap (duo s)).length=2*xs.length := by
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
        have h : (duo s x).length=2 := by cases s <;> rfl
        omega
    rw [size,A.len]

def hamming (xs ys : List Bool) :=
  ((xs.zip ys).filter (fun z => z.1!=z.2)).length

theorem mismatch (xs ys : List Bool) :
    OVGate.hits ((xs.flatMap (duo false)).zip (ys.flatMap (duo true)))=hamming xs ys := by
  induction xs generalizing ys with
  | nil => simp [hamming,OVGate.hits]
  | cons x xs ih =>
    cases ys with
    | nil => simp [hamming,OVGate.hits]
    | cons y ys =>
      have step := ih ys
      unfold OVGate.hits hamming at *
      cases x <;> cases y <;> simp [duo,List.zip,List.zipWith] at * <;> omega

theorem hammingBalls (m d H : Nat) (mp : 0<m) (dp : 0<d) (small : H≤d) :
    ∃ hs : List Nat, ∀ (A B : Rows m d) (k : Nat), k≤span m (10*(2*d)) →
      (test (width m (10*(2*d))) k (text (expand false (splitBits false A)))
        (pattern (expand true (splitBits true B)) hs) ↔
        ∃ p : Alignments.Pair m m, k=center (10*(2*d)) p ∧
          hamming (A.bits p.1) (B.bits p.2)≤H) := by
  obtain ⟨hs,_,_,_,ok⟩ := independent m (2*d) H mp (by omega) (by omega)
  refine ⟨hs,?_⟩
  intro A B k hk
  rw [ok _ _ _ hk]
  simp only [both,splitBits,mismatch]
#print axioms centers
#print axioms booleanProduct
#print axioms mismatch
#print axioms hammingBalls
end Placed
