import RegisterLower
import DetUpper

/-! Entire deterministic register theorem. Both sides use the same model.
The cyclic witnesses come with a certificate in terms of raw natural-number
messages, the actual ordinary sum of those messages reduced modulo M. -/
namespace Register
open Counting RegisterLower UniqueSum
variable {G : Type} [Group G]

def Works (t n D : Nat) (e : Code G) (d : G → Nat) :=
    ∀ x, Fits t n x → count t x ≤ d (msg t e x)+D ∧ d (msg t e x) ≤ count t x+D

def Feasible (t n D M : Nat) : Prop :=
    ∃ (G : Type) (g : Group G), g.elems.length = M ∧
      ∃ (e : Code G) (d : G → Nat), @Works G g t n D e d

def Cyclic (t n D M : Nat) : Prop :=
    0 < M ∧ ∃ enc dec, DetUpper.Works t n D M enc dec

def Optimal (t n D M : Nat) :=
    Feasible t n D M ∧ ∀ k, Feasible t n D k → M ≤ k

theorem collision {t n D : Nat} {e : Code G} {d : G → Nat} (w : Works t n D e d) :
    Collision t n D e := by
  intro x y hx hy eq
  have a := (w x hx).1
  have b := (w y hy).2
  rw [eq] at a
  omega

theorem nonempty {t n D M : Nat} (h : Feasible t n D M) : 0<M := by
  obtain ⟨G,g,rfl,e,d,_⟩ := h
  exact List.length_pos_of_mem (g.complete 0)

theorem fits {t n D M : Nat} (h : Feasible t n D M) :
    t*(t*n-2*D) ≤ 2*(M-1)*(t+2*D) := by
  obtain ⟨G,g,rfl,e,d,w⟩ := h
  exact lower t n D e (collision w)

theorem coincide (t : Nat) (f : Nat → G) :
    accum t f = RegisterBridge.accum t f := by
  induction t with
  | zero => rfl
  | succ k ih =>
    rw [accum,RegisterBridge.accum,ih]

theorem implements {t n D M : Nat} (h : Cyclic t n D M) : Feasible t n D M := by
  obtain ⟨hp,enc,dec,ok⟩ := h
  letI : NeZero M := ⟨Nat.ne_of_gt hp⟩
  letI : Group (Fin M) := RegisterBridge.cyclicGroup M
  refine ⟨Fin M, inferInstance,RegisterBridge.order M,
    fun i x => Fin.ofNat' M (enc i x),fun g => dec g.val,?_⟩
  intro x hx
  dsimp only [msg]
  rw [coincide]
  have eq := RegisterBridge.accum_val M t (fun i => enc i (x i))
  dsimp only at eq
  erw [eq]
  exact ok x hx

theorem cover {t n D M : Nat} (h : Feasible t n D M) :
    t*n ≤ n*(M-1)+2*D ∧ (D=0 → t*n+1 ≤ M) := by
  obtain ⟨G,g,rfl,e,d,w⟩ := h
  have c := collision w
  obtain ⟨z,fit,h,spread⟩ := minimum t n D e c
  obtain ⟨gap,spend,loc⟩ := gapBudget t n D e c
  let q : Inputs := fun i => cost (e i) (z i)
  have hq := budget t e z h
  have r := bound (Region t e z)
  have b : count t q ≤ g.elems.length-1 := by unfold q; omega
  have u : ∀ i, i<t → z i ≤ q i*(gap i+1) := fun i hi =>
    pay (e i) (z i) (gap i) (sep _ _ _ h i hi)
      (fun x y hx => loc i x y (Nat.le_trans hx (fit i hi)))
  constructor
  · have v := Counting.mono t z (fun i => n*q i) (fun i hi => by
      dsimp
      have a := u i hi
      by_cases j : q i=0
      · rw [j,Nat.zero_mul] at a
        omega
      · have l := Nat.mul_le_mul_left n (show 1 ≤ q i by omega)
        rw [Nat.mul_one] at l
        exact Nat.le_trans (fit i hi) l)
    rw [scale] at v
    have := Nat.mul_le_mul_left n b
    omega
  · intro eq
    have v := Counting.mono t z q fun i hi => by
      have s := Counting.single t i gap hi
      have a := u i hi
      rwa [show gap i=0 by omega,Nat.zero_add,Nat.mul_one] at a
    omega

theorem exactSum (t n : Nat) : Optimal t n 0 (t*n+1) := by
  constructor
  · apply implements
    refine ⟨by omega, DetUpper.code t 1, fun y => y, ?_⟩
    have h := DetUpper.floor_protocol t n 0 t 1 (by omega) (by omega) (by simp)
    simpa using h
  · exact fun _ h => (cover h).2 rfl

theorem binary (t D : Nat) : Optimal t 1 D (t-2*D+1) := by
  constructor
  · apply implements
    refine ⟨by omega, DetUpper.code (t-2*D) 1, fun y => y + (t-(t-2*D))/2, ?_⟩
    have h := DetUpper.floor_protocol t 1 D (t-2*D) 1 (by omega) (by omega)
      (by simp; omega)
    simpa using h
  · intro k h
    have le := (cover h).1
    rw [Nat.one_mul,Nat.mul_one] at le
    have := nonempty h
    omega

#print axioms implements
#print axioms fits
#print axioms exactSum
#print axioms binary

/-- One cyclic protocol uses at most three bits beyond *every* valid
    deterministic protocol, regardless of its finite abelian group. -/
theorem threeBits (t n D : Nat) (ht : 0<t) :
    ∃ k, Cyclic t n D k ∧ Feasible t n D k ∧
      (k-1)*(t+2*D) ≤ 4*t*(t*n-2*D)+(t+2*D) ∧
      ∀ M, Feasible t n D M → k ≤ 8*M := by
  obtain ⟨k,hk,e,d,w,up⟩ := DetUpper.upper t n D ht
  have cc : Cyclic t n D k := ⟨hk,e,d,w⟩
  refine ⟨k,cc,implements cc,up,?_⟩
  intro M hM
  have low := fits hM
  have pos := nonempty hM
  let b := t+2*D
  have bpos : 0<b := by unfold b; omega
  have l := Nat.mul_le_mul_left 4 low
  rw [← Nat.mul_assoc 4 t,← Nat.mul_assoc 4,← Nat.mul_assoc 4] at l
  rw [Nat.sub_mul,Nat.one_mul] at up
  rw [Nat.mul_assoc (4*2), Nat.sub_mul,Nat.one_mul] at l
  have bb := Nat.mul_le_mul_right (t+2*D) (show 1 ≤ M by omega)
  rw [Nat.one_mul] at bb
  apply Nat.le_of_mul_le_mul_right _ bpos
  unfold b
  rw [Nat.mul_assoc]
  omega

theorem capacity (t n D : Nat) (ht : 0<t) :
    ∃ M, Optimal t n D M ∧ t*(t*n-2*D) ≤ 2*(M-1)*(t+2*D) ∧
      (M-1)*(t+2*D) ≤ 4*t*(t*n-2*D)+(t+2*D) ∧
      ∃ k, Cyclic t n D k ∧ M ≤ k ∧ k ≤ 8*M := by
  obtain ⟨k,cyc,feas,bound,sim⟩ := threeBits t n D ht
  obtain ⟨M,hM,best⟩ := least (Feasible t n D) k feas
  have le := best k feas
  exact ⟨M,⟨hM,best⟩,fits hM,Nat.le_trans (Nat.mul_le_mul_right _
    (show M-1 ≤ k-1 by omega)) bound,k,cyc,le,sim M hM⟩

theorem bitWidth (t n D : Nat) (ht : 0<t) :
    ∃ k, Cyclic t n D k ∧ ∀ M w, Feasible t n D M → M ≤ 2^w → k ≤ 2^(w+3) := by
  obtain ⟨k,h,_,_,sim⟩ := threeBits t n D ht
  refine ⟨k,h,?_⟩
  intro M w good fitsM
  rw [Nat.pow_add,Nat.mul_comm]
  exact Nat.le_trans (sim M good) (Nat.mul_le_mul_left 8 fitsM)

#print axioms threeBits
#print axioms capacity
#print axioms bitWidth

end Register
