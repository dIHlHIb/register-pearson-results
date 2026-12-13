import OVSignal

/-! An explicit family of monotone text/template signals whose passing
    legal shifts need quadratically many closed intervals in row count. -/
namespace Quadratic
open Placed

def zeroRows (m : Nat) : Rows m 1 := ⟨fun _ => [false],fun _ => rfl⟩

def slots (N k : Nat) := ∃ j, j<N ∧ k=j*512

def covered (xs : List (Nat × Nat)) (k : Nat) :=
  ∃ I, I∈xs ∧ I.1≤k ∧ k≤I.2

def singletons (N : Nat) : List (Nat × Nat) :=
  (List.range N).map fun j => (j*512,j*512)

theorem canonical (N : Nat) :
    (singletons N).length=N ∧ ∀ k, covered (singletons N) k ↔ slots N k := by
  refine ⟨by simp [singletons],?_⟩
  intro k
  constructor
  · rintro ⟨I,mem,left,right⟩
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mem
    exact ⟨j,List.mem_range.mp hj,by omega⟩
  · rintro ⟨j,hj,rfl⟩
    exact ⟨(j*512,j*512),List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩,
      Nat.le_refl _,Nat.le_refl _⟩

private theorem containsLength (a b : List Nat) (nd : a.Nodup)
    (contains : ∀ x, x∈a → x∈b) : a.length≤b.length := by
  induction a generalizing b with
  | nil => simp
  | cons x a ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    have used := contains x (by simp)
    have spare := ih (b.erase x) rest (by
      intro y hy
      have ne : y≠x := by intro h; exact fresh (h ▸ hy)
      exact (List.mem_erase_of_ne ne).mpr (contains y (by simp [hy])))
    rw [List.length_erase_of_mem used] at spare
    have positive := List.length_pos_of_mem used
    simp only [List.length_cons]
    omega

/-- Every passing shift must be the left endpoint of an interval: its preceding
    shift, whenever it exists, fails. Agreement outside the legal domain is unnecessary. -/
theorem intervalsLower (N : Nat) (xs : List (Nat × Nat))
    (repr : ∀ k, k≤N*512 → (covered xs k ↔ slots N k)) : N≤xs.length := by
  have incl (j : Nat) (hj : j∈List.range N) : j∈xs.map (fun I => I.1/512) := by
    have lt := List.mem_range.mp hj
    have hk : j*512≤N*512 := by omega
    obtain ⟨I,mem,left,right⟩ := (repr (j*512) hk).mpr ⟨j,lt,rfl⟩
    have endpoint : I.1=j*512 := by
      by_cases eq : I.1=j*512
      · exact eq
      · have prev : covered xs (j*512-1) := ⟨I,mem,by omega,by omega⟩
        obtain ⟨q,_,hq⟩ := (repr _ (by omega)).mp prev
        omega
    exact List.mem_map.mpr ⟨I,mem,by rw [endpoint,Nat.mul_div_cancel _ (by decide)]⟩
  have h := containsLength _ _ List.nodup_range incl
  simpa using h

theorem hitSlots (m k : Nat) (mp : 0<m) : hitsAt (zeroRows m) (zeroRows m) k ↔ slots (m*m) k := by
  constructor
  · rintro ⟨p,h,_⟩
    refine ⟨Alignments.rank p,?_,h⟩
    have bound := Alignments.offset_lt (S:=1) (by decide) p
    simpa [Alignments.offset] using bound
  · rintro ⟨j,lt,rfl⟩
    let p : Alignments.Pair m m :=
      (⟨j/m,(Nat.div_lt_iff_lt_mul mp).mpr lt⟩,⟨j%m,Nat.mod_lt _ mp⟩)
    have rank : Alignments.rank p=j := by
      change j/m*m+j%m=j
      rw [Nat.mul_comm (j/m),Nat.div_add_mod]
    refine ⟨p,?_,?_⟩
    · change j*512=Alignments.rank p*512
      rw [rank]
    · simp [both,zeroRows]

/-- The same real signals work simultaneously at every legal shift. Their
    exact match set is the explicit singleton cover; arbitrary interval covers
    require just as many entries, even if they extend past the legal domain. -/
theorem signal (m : Nat) (mp : 0<m) :
    ∃ hs : List Nat,
      (∀ i : Int, 0≤i →
        (3≤text (zeroRows m) (i+1)-text (zeroRows m) i ∧
          text (zeroRows m) (i+1)-text (zeroRows m) i≤5) ∧
        (3≤pattern (zeroRows m) hs (i+1)-pattern (zeroRows m) hs i ∧
          pattern (zeroRows m) hs (i+1)-pattern (zeroRows m) hs i≤5)) ∧
      (∀ k, (k≤span m 1 ∧ test (Combined.width m 1) k (text (zeroRows m)) (pattern (zeroRows m) hs))
        ↔ slots (m*m) k) ∧
      ∀ xs : List (Nat × Nat),
        (∀ k, k≤span m 1 → (covered xs k ↔
          test (Combined.width m 1) k (text (zeroRows m)) (pattern (zeroRows m) hs))) →
        m*m≤xs.length := by
  obtain ⟨hs,_,_,_,_,slopes,tests⟩ := reduction (zeroRows m) (zeroRows m) mp (by decide)
  have legal (k : Nat) (hk : k≤span m 1) := (tests k hk).trans (hitSlots m k mp)
  refine ⟨hs,slopes,?_,?_⟩
  · intro k
    constructor
    · rintro ⟨hk,tested⟩
      exact (legal k hk).mp tested
    · intro slot
      obtain ⟨j,hj,rfl⟩ := slot
      have hk : j*512≤span m 1 := by change j*512≤(m*m)*512; omega
      exact ⟨hk,(legal _ hk).mpr ⟨j,hj,rfl⟩⟩
  · intro xs repr
    exact intervalsLower (m*m) xs (fun k hk => (repr k hk).trans (legal k hk))

#print axioms canonical
#print axioms intervalsLower
#print axioms hitSlots
#print axioms signal
end Quadratic
