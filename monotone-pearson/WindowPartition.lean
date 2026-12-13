import PieceSigns
import CutBudget

/-! Partition a sampled Boolean predicate by two integer counters. Within
a block neither the width quota nor the accumulated weight quota changes.
Distinct blocks are counted by total counter increments, even if one input
weight jumps over several quotas at once. -/
namespace WindowPartition
open PieceSigns

def pref : Nat → (Nat → Nat) → Nat
  | 0,_ => 0
  | n+1,w => pref n w + w n

private theorem span (a b m : Nat) (pos : 0<m) (eq : a/m=b/m) : b<a+m := by
  have r := Nat.mod_lt b pos
  have ea := Nat.div_add_mod a m
  have eb := Nat.div_add_mod b m
  rw [eq] at ea
  omega

private theorem splitAt (s : Nat → Bool) (o len : Nat) :
    switches (o+len) s = switches o s + switches len (fun i => s (o+i)) := by
  induction len with
  | zero => simp [switches]
  | succ len ih => rw [Nat.add_succ,switches,ih,switches]; simp only [Nat.add_assoc]

private theorem one (a b : Bool) : jump a b ≤ 1 := by
  unfold jump
  split <;> omega

/-- A monotone counter can certify blocks without constructing a list of cuts. -/
theorem atRank (s : Nat → Bool) (R : Nat → Nat) (n : Nat)
    (mono : ∀ i j, i≤j → j≤n → R i≤R j)
    (piece : ∀ o len, o+len≤n → R o=R (o+len) →
      switches len (fun i => s (o+i))≤9) :
    switches n s ≤ 9+10*R n := by
  have last (j : Nat) (hj : j≤n) :
      ∃ o, o≤j ∧ R o=R j ∧ switches o s≤10*R o := by
    induction j with
    | zero => exact ⟨0,by omega,rfl,Nat.zero_le _⟩
    | succ j ih =>
      obtain ⟨o,oj,eq,low⟩ := ih (by omega)
      by_cases same : R j=R (j+1)
      · exact ⟨o,by omega,eq.trans same,low⟩
      · refine ⟨j+1,Nat.le_refl _,rfl,?_⟩
        have rise := mono j (j+1) (by omega) hj
        have e : o+(j-o)=j := by omega
        have part := piece o (j-o) (by omega) (by rw [e,eq])
        have glue := splitAt s o (j-o)
        rw [e] at glue
        have := one (s j) (s (j+1))
        rw [switches]
        omega
  obtain ⟨o,oj,eq,low⟩ := last n (Nat.le_refl _)
  have e : o+(n-o)=n := by omega
  have part := piece o (n-o) (by omega) (by rw [e,eq])
  have glue := splitAt s o (n-o)
  rw [e] at glue
  omega

private theorem divMono {a b : Nat} {k : Nat} (pos : 0<k)
    (le : a≤b) : a/k≤b/k :=
  (Nat.le_div_iff_mul_le pos).mpr (Nat.le_trans (Nat.div_mul_le_self _ _) le)

theorem partition (s : Nat → Bool) (P : Nat → Nat) (n h A : Nat)
    (pos : 0<h) (mono : ∀ i j, i≤j → j≤n → P i ≤ P j)
    (piece : ∀ o len, o+len≤n → len<h → P (o+len)≤P o + A →
      switches len (fun i => s (o+i))≤9) :
    runs n s ≤ 5*(1+n/h+P n/(A+1)) := by
  let R := fun i => i/h + P i/(A+1)
  have inc (i j : Nat) (ij : i≤j) (jn : j≤n) : R i≤R j :=
    Nat.add_le_add (divMono pos ij) (divMono (by omega : 0<A+1) (mono i j ij jn))
  have bound := atRank s R n inc (by
    intro o len hi eq
    unfold R at eq
    have a := divMono pos (show o≤o+len by omega)
    have b := divMono (by omega : 0<A+1) (mono o (o+len) (by omega) hi)
    have := span o (o+len) h pos (by omega)
    have := span (P o) (P (o+len)) (A+1) (by omega) (by omega)
    exact piece o len hi (by omega) (by omega))
  have ends := runCount n s
  unfold R at bound
  split at ends <;> split at ends <;> omega

def width (W B : Nat) := (W+B-1)/B
def quota (W B G : Nat) := W^3/(8*G*(width W B)^3)

theorem sizes (W B : Nat) (wp : 0<W) (bp : 0<B) :
    0<width W B ∧ W≤width W B*B ∧ width W B*B≤W+B-1 := by
  have e := Nat.div_add_mod (W+B-1) B
  have r := Nat.mod_lt (W+B-1) bp
  rw [Nat.mul_comm] at e
  unfold width
  have low : W≤(W+B-1)/B*B := by omega
  refine ⟨?_,low,by omega⟩
  apply Nat.lt_of_not_ge
  intro z
  rw [Nat.eq_zero_of_le_zero z, Nat.zero_mul] at low
  omega

theorem raw (s : Nat → Bool) (n : Nat) : runs n s ≤ n+1 := by
  have bound : switches n s ≤ n := by
    induction n with
    | zero => exact Nat.le_refl 0
    | succ n ih =>
      have := one (s n) (s (n+1))
      rw [switches]
      omega
  have ends := runCount n s
  split at ends <;> split at ends <;> omega

theorem cost (s : Nat → Bool) (P : Nat → Nat) (n W B G mass forced : Nat)
    (wp : 0<W) (bp : 0<B) (gp : 0<G) (nw : n≤W) (bal : mass*G≤B^4)
    (bill : P n≤mass+(quota W B G+1)*forced)
    (mono : ∀ i j, i≤j → j≤n → P i ≤ P j)
    (piece : ∀ o len, o+len≤n → len<width W B → P (o+len)≤P o + quota W B G →
      switches len (fun i => s (o+i))≤9) :
    runs n s≤5*(1+65*B+forced) := by
  by_cases long : W≤B
  · have := raw s n
    omega
  obtain ⟨pos,large,short⟩ := sizes W B wp bp
  have base := partition s P n _ _ pos mono piece
  have bin : width W B*B≤2*W := by omega
  have num : n/width W B ≤ B := by
    apply Nat.le_of_mul_le_mul_left _ pos
    exact Nat.le_trans (Nat.mul_div_le _ _) (by omega)
  let d := quota W B G+1
  have count := CutBudget.count W B (width W B) G mass (mass/d) wp bp bin gp pos bal
    (Nat.mul_div_le _ _)
  have tot : P n /d ≤ mass/d + forced := by
    have low := Nat.mul_div_le (P n) d
    have rem := Nat.mod_lt mass (by unfold d; omega : 0<d)
    have eq := Nat.div_add_mod mass d
    apply Nat.lt_succ_iff.mp
    apply Nat.lt_of_mul_lt_mul_left (a:=d)
    rw [Nat.mul_succ,Nat.mul_add]
    change P n≤mass+d*forced at bill
    omega
  unfold d at count tot
  omega

#print axioms atRank
#print axioms partition
#print axioms cost
end WindowPartition
