import PieceSigns
import OutputBudget
import MarginRows
import SparseShape

/-! Counting isolated matches directly as true runs. The lower-bound
family has linearly many segment starts, including all padding. -/
namespace MarginScale
open PieceSigns

private theorem monotone {s : Nat → Bool} {i j : Nat} (le : i≤j) :
    runs i s≤runs j s := by
  induction j with
  | zero => simp [show i=0 by omega]
  | succ j ih =>
    by_cases atEnd : i=j+1
    · exact Nat.le_of_eq (congrArg (fun k => runs k s) atEnd)
    rw [runs]
    have := ih (by omega)
    omega

theorem many {s : Nat → Bool} {m : Nat} (mp : 0<m)
    (ok : ∀ i, i≤m*m*5120 → (s i=true ↔ ∃ j, j<m*m ∧ i=j*5120)) :
    m*m≤PieceSigns.runs (m*m*5120) s := by
  have size := Nat.mul_pos mp mp
  have step (j : Nat) (top : j<m*m) : j+1≤runs (j*5120) s := by
    induction j with
    | zero =>
      have yes : s 0=true := (ok 0 (by omega)).mpr ⟨0,by omega,rfl⟩
      rw [show 0*5120=0 by decide,runs,yes]
      exact Nat.le_refl 1
    | succ j ih =>
      let n := (j+1)*5120-1
      have e : (j+1)*5120=n+1 := by unfold n; omega
      have hit := (ok (n+1) (by omega)).mpr ⟨j+1,top,e.symm⟩
      have miss : s n=false := by
        cases b : s n with
        | false => rfl
        | true =>
          obtain ⟨a,_,eq⟩ := (ok n (by omega)).mp b
          omega
      have prior := Nat.le_trans (ih (by omega)) (monotone (show j*5120≤n by omega))
      rw [e,runs,miss,hit]
      change j+1+1≤runs n s+1
      omega
  have last := step (m*m-1) (by omega)
  have := Nat.le_trans last (monotone (show (m*m-1)*5120≤m*m*5120 by omega))
  omega

theorem cover {x : CorrelationKernel.Seq} {r N : Nat} (shape : Placed.Sparse r x) :
    MarginRows.Segments x N r := by
  obtain ⟨xs,n,ok⟩ := shape
  refine ⟨xs.map (·+2),by simpa using n,?_⟩
  intro i lo _ ne
  have keep : i-2∈xs := by
    apply Classical.byContradiction
    intro miss
    have h := CorrelationKernel.d2_zero_of_equal_step x (i-2) (ok _ miss)
    rw [Nat.sub_add_cancel lo] at h
    exact ne h
  exact Or.inl (List.mem_map.mpr ⟨_,keep,Nat.sub_add_cancel lo⟩)

private theorem width_bound {m : Nat} (mp : 0<m) :
    Combined.width m 10<2^(23+m+m) := by
  have power (k : Nat) : k<2^k := by
    induction k with
    | zero => decide
    | succ k ih => rw [Nat.pow_succ]; omega
  have sq := Nat.mul_le_mul (Nat.le_of_lt (power m)) (Nat.le_of_lt (power m))
  have sz := Nat.mul_pos mp mp
  rw [Nat.pow_add,Nat.pow_add,Nat.mul_assoc]
  unfold Combined.width
  omega

theorem budget {m h : Nat} (mp : 0<m) (hp : h≤(Combined.width m 10).log2+21856) :
    m*(26*(10+1))+(m*(26*(10+1))+26*h+26) ≤ 1000000*m := by
  have pos : Combined.width m 10≠0 := by unfold Combined.width; omega
  have low : (Combined.width m 10).log2 < 23+m+m := by
    apply Nat.lt_of_not_ge
    intro big
    exact Nat.not_le_of_gt (width_bound mp) ((Nat.le_log2 pos).mp big)
  omega

theorem witness (a b C : Nat) (below : 6*a<b) :
    ∃ m : Nat, 0<m ∧ (C*(1000000*m))^b*(25*(Combined.width m 10)^3)^a < (m*m)^b := by
  obtain ⟨m,mp,win⟩ := OutputBudget.witness a b (25*(C*1000000)) below
  refine ⟨m,mp,Nat.lt_of_le_of_lt ?_ win⟩
  let X := C*(1000000*m)
  let Y := (Combined.width m 10)^3
  calc
    _ = (25^a*X^b)*Y^a := by rw [Nat.mul_pow 25]; unfold X Y; ac_rfl
    _ ≤ (25^b*X^b)*(2*Y)^a := Nat.mul_le_mul
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<25) (by omega)))
        (Nat.pow_le_pow_left (by omega) _)
    _ = _ := by rw [←Nat.mul_pow]; unfold X Y; simp only [Nat.mul_assoc]

#print axioms many
#print axioms cover
#print axioms budget
#print axioms witness
end MarginScale
