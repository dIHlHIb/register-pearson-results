import Std

/-! Row-major alignment centers and exact integer geometry of two packet
families. Indices into rows and Boolean coordinates are bounded by construction. -/
namespace Alignments

abbrev Pair (m n : Nat) := Fin m × Fin n

def rank {m n : Nat} (p : Pair m n) := p.1.val * n + p.2.val
def offset {m n : Nat} (S : Nat) (p : Pair m n) := rank p * S

theorem rank_div {m n : Nat} (p : Pair m n) : rank p / n = p.1.val := by
  rw [rank, Nat.mul_comm p.1.val n, Nat.mul_add_div (Nat.zero_lt_of_lt p.2.isLt),
    Nat.div_eq_of_lt p.2.isLt, Nat.add_zero]

theorem rank_mod {m n : Nat} (p : Pair m n) : rank p % n = p.2.val := by
  rw [rank, Nat.mul_comm p.1.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]

theorem offset_injective {m n S : Nat} (hS : 0 < S) {p q : Pair m n}
    (he : offset S p = offset S q) : p = q := by
  have hr : rank p = rank q := Nat.mul_right_cancel hS he
  apply Prod.ext
  · apply Fin.ext
    rw [← rank_div p, ← rank_div q, hr]
  · apply Fin.ext
    rw [← rank_mod p, ← rank_mod q, hr]

theorem offset_lt {m n S : Nat} (hS : 0 < S) (p : Pair m n) :
    offset S p < m * n * S := by
  apply Nat.mul_lt_mul_of_pos_right _ hS
  have h := Nat.mul_le_mul_right n p.1.isLt
  rw [Nat.succ_mul] at h
  have := p.2.isLt
  unfold rank
  omega

def Near (k : Int) (w s : Nat) : Prop := ((s : Int) - k).natAbs ≤ w

private theorem abs_le (z : Int) (w : Nat) :
    z.natAbs ≤ w ↔ -(w : Int) ≤ z ∧ z ≤ (w : Int) := by
  cases z <;> simp [Int.natAbs] <;> omega

theorem unique_near {m n S w : Nat} (sep : 2*w < S) {k : Int} {p q : Pair m n}
    (hp : Near k w (offset S p)) (hq : Near k w (offset S q)) : p = q := by
  obtain ⟨pl,pu⟩ := (abs_le _ _).mp hp
  obtain ⟨ql,qu⟩ := (abs_le _ _).mp hq
  unfold offset at pl pu ql qu
  have exclude (a b : Nat) (lt : a < b)
      (close : (↑(b*S) : Int) - ↑(a*S) ≤ 2*(w : Int)) : False := by
    have h := Nat.mul_le_mul_right S lt
    rw [Nat.succ_mul] at h
    omega
  have hr : rank p = rank q := by
    rcases Nat.lt_trichotomy (rank p) (rank q) with h | h | h
    · exact False.elim (exclude _ _ h (by omega))
    · exact h
    · exact False.elim (exclude _ _ h (by omega))
  exact offset_injective (by omega : 0 < S) (congrArg (fun r => r*S) hr)

def leftOrigin (base : Int) (i n S : Nat) : Int := base + ↑(i*n*S)
def rightOrigin (base : Int) (j S : Nat) : Int := base - ↑(j*S)

theorem origin_gap {m n : Nat} (base : Int) (S : Nat) (p : Pair m n) :
    leftOrigin base p.1.val n S - rightOrigin base p.2.val S = ↑(offset S p) := by
  simp only [leftOrigin, rightOrigin, offset, rank, Nat.add_mul, Int.ofNat_add]
  omega

theorem shifted_gap_zero_iff {m n : Nat} (base k : Int) (S : Nat) (p : Pair m n) :
    leftOrigin base p.1.val n S - (rightOrigin base p.2.val S + k) = 0 ↔
      k = ↑(offset S p) := by
  have := origin_gap base S p
  omega

/-- Two sample coordinates coincide only within the radius of their own center. -/
theorem near_of_coincidence {m n S w u v : Nat} {p : Pair m n} {base k : Int}
    (hu : u ≤ w) (hv : v ≤ w)
    (hit : leftOrigin base p.1.val n S + u = rightOrigin base p.2.val S + k + v) :
    Near k w (offset S p) := by
  apply (abs_le _ _).mpr
  have := origin_gap base S p
  omega

theorem unique_coincidence {m n S w : Nat} {p q : Pair m n} {base k : Int}
    (sep : 2*w < S)
    (hp : ∃ u v : Nat, u ≤ w ∧ v ≤ w ∧
      leftOrigin base p.1.val n S + u = rightOrigin base p.2.val S + k + v)
    (hq : ∃ u v : Nat, u ≤ w ∧ v ≤ w ∧
      leftOrigin base q.1.val n S + u = rightOrigin base q.2.val S + k + v) :
    p = q := by
  obtain ⟨_,_,hu,hv,he⟩ := hp
  obtain ⟨_,_,hu',hv',he'⟩ := hq
  exact unique_near sep (near_of_coincidence hu hv he) (near_of_coincidence hu' hv' he')

/-- At the exact center, length-eight coordinate packets line up precisely when
both their coordinate number and their internal sample index agree. -/
theorem coordinate_hit_iff {m n : Nat} (base : Int) (S : Nat) (p : Pair m n)
    (a b : Nat) (u v : Fin 8) :
    leftOrigin base p.1.val n S + ↑(8*a + u.val) =
      rightOrigin base p.2.val S + ↑(offset S p) + ↑(8*b + v.val) ↔
    a = b ∧ u = v := by
  have := origin_gap base S p
  have hu := u.isLt
  have hv := v.isLt
  constructor
  · intro h
    refine ⟨by omega, Fin.ext (by omega)⟩
  · rintro ⟨rfl,rfl⟩
    omega

abbrev Bits (m d : Nat) := Fin m → Fin d → Bool

/-- A sample of an active length-eight packet in the text meets a sample of an
active packet in the shifted pattern. The row pair and both coordinates may differ. -/
def activeCollision {m n d : Nat} (A : Bits m d) (B : Bits n d)
    (base : Int) (S : Nat) (k : Int) : Prop :=
  ∃ (q : Pair m n) (a b : Fin d) (u v : Fin 8),
    A q.1 a = true ∧ B q.2 b = true ∧
    leftOrigin base q.1.val n S + ↑(8*a.val + u.val) =
    rightOrigin base q.2.val S + k + ↑(8*b.val + v.val)

theorem active_at_center_iff {m n d S : Nat} (A : Bits m d) (B : Bits n d)
    (base : Int) (sep : 2*(8*d) < S) (p : Pair m n) :
    activeCollision A B base S ↑(offset S p) ↔ ∃ a, A p.1 a = true ∧ B p.2 a = true := by
  constructor
  · rintro ⟨q,a,b,u,v,ha,hb,meet⟩
    have hi := a.isLt
    have hj := b.isLt
    have hu := u.isLt
    have hv := v.isLt
    have nearQ := near_of_coincidence (p := q) (w := 8*d)
      (u := 8*a.val+u.val) (v := 8*b.val+v.val) (by omega) (by omega) meet
    have nearP : Near ↑(offset S p) (8*d) (offset S p) := by simp [Near]
    obtain rfl := unique_near sep nearQ nearP
    have eq := ((coordinate_hit_iff base S q a.val b.val u v).mp meet).1
    exact ⟨a, ha, (Fin.ext eq : a = b) ▸ hb⟩
  · rintro ⟨a,ha,hb⟩
    exact ⟨p,a,a,0,0,ha,hb,(coordinate_hit_iff base S p a.val a.val 0 0).mpr ⟨rfl,rfl⟩⟩

private theorem enum_mem {n : Nat} (a : Fin n) : a ∈ List.finRange n :=
  List.mem_ofFn.mpr ⟨a,rfl⟩

private theorem enum_nodup (n : Nat) : (List.finRange n).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hlt eq
  have e := congrArg Fin.val eq
  simp [List.finRange, List.getElem_ofFn] at e
  omega

def pairs (m n : Nat) : List (Pair m n) :=
  (List.finRange m).flatMap fun i => (List.finRange n).map (fun j => (i,j))

theorem pairs_complete {m n : Nat} (p : Pair m n) : p ∈ pairs m n := by
  apply List.mem_flatMap.mpr
  exact ⟨p.1,enum_mem _,List.mem_map.mpr ⟨p.2,enum_mem _,rfl⟩⟩

theorem pairs_nodup (m n : Nat) : (pairs m n).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro i _
    apply List.pairwise_map.mpr
    exact (enum_nodup n).imp fun ne eq => ne (congrArg Prod.snd eq)
  · apply (enum_nodup m).imp
    intro i j ne x hx y hy eq
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
    exact ne (congrArg Prod.fst eq)

/-- Ordinary Boolean dot product, as a count of shared true coordinates. -/
def dot {m n d : Nat} (A : Bits m d) (B : Bits n d) (p : Pair m n) :=
  (List.finRange d).countP (fun a => A p.1 a && B p.2 a)

theorem dot_zero_iff {m n d : Nat} (A : Bits m d) (B : Bits n d) (p : Pair m n) :
    dot A B p = 0 ↔ ¬∃ a, A p.1 a = true ∧ B p.2 a = true := by
  rw [dot, List.countP_eq_zero]
  simp [enum_mem]

/-- Filter the actual candidate centers by the geometric collision test. This
count concerns coordinate packets; the Pearson threshold gate is separate. -/
noncomputable def cleanCenters {m n d : Nat} (A : Bits m d) (B : Bits n d)
    (base : Int) (S : Nat) : List Nat := by
  classical
  exact ((pairs m n).map (offset S)).filter
    (fun k : Nat => decide (¬ activeCollision A B base S (k : Int)))

theorem cleanCenters_nodup {m n d S : Nat} (A : Bits m d) (B : Bits n d)
    (base : Int) (hS : 0 < S) : (cleanCenters A B base S).Nodup := by
  apply List.Pairwise.filter
  apply List.pairwise_map.mpr
  exact (pairs_nodup m n).imp fun ne eq => ne (offset_injective hS eq)

theorem clean_count_eq_orthogonal_pairs {m n d S : Nat} (A : Bits m d) (B : Bits n d)
    (base : Int) (sep : 2*(8*d) < S) :
    (cleanCenters A B base S).length = (pairs m n).countP (fun p => decide (dot A B p = 0)) := by
  classical
  unfold cleanCenters
  rw [← List.countP_eq_length_filter, List.countP_map]
  apply List.countP_congr
  intro p _
  simp only [Function.comp_apply, decide_eq_true_eq]
  rw [active_at_center_iff A B base sep p, dot_zero_iff]

#print axioms offset_injective
#print axioms offset_lt
#print axioms unique_near
#print axioms shifted_gap_zero_iff
#print axioms unique_coincidence
#print axioms coordinate_hit_iff
#print axioms active_at_center_iff
#print axioms pairs_complete
#print axioms pairs_nodup
#print axioms cleanCenters_nodup
#print axioms clean_count_eq_orthogonal_pairs

end Alignments
