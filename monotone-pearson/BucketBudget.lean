import BucketTail

/-! A coarse-grid elementary pair can be charged to at most two
    distinct bins. An exact pair location belongs to at most one
    of a family of disjoint refinement intervals. -/
namespace BucketBudget
open BucketTail

def sumAbs (xs : List Event) := (xs.map (fun x => x.2.natAbs)).sum

private theorem add {α : Type} (ks : List α) (a b : α → Nat) :
    (ks.map (fun k => a k+b k)).sum=(ks.map a).sum+(ks.map b).sum := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    omega

private theorem row {α : Type} (ks : List α) (xs : List Event) (f : α → Event → Nat)
    (C : Nat) (each : ∀ x, (ks.map (fun k => f k x)).sum≤C*x.2.natAbs) :
    (ks.map (fun k => (xs.map (f k)).sum)).sum≤C*sumAbs xs := by
  unfold sumAbs
  induction xs with
  | nil =>
    clear each
    induction ks with
    | nil => simp
    | cons k ks ih => simpa using ih
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,Nat.mul_add]
    rw [add ks (fun k => f k x) (fun k => (xs.map (f k)).sum)]
    exact Nat.add_le_add (each x) ih

def charge {α : Type} (w : α → Nat → Nat → Nat) (k : α) (xs ys : List Event) : Nat :=
  (xs.map (fun x => (ys.map (fun y => x.2.natAbs*y.2.natAbs*w k x.1 y.1)).sum)).sum

theorem bounded {α : Type} (w : α → Nat → Nat → Nat) (ks : List α) (xs ys : List Event)
    (C : Nat) (each : ∀ i j, (ks.map (fun k => w k i j)).sum≤C) :
    (ks.map (fun k => charge w k xs ys)).sum≤C*sumAbs xs*sumAbs ys := by
  unfold charge
  rw [Nat.mul_right_comm C]
  apply row
  intro x
  rw [Nat.mul_right_comm C]
  apply row
  intro y
  have factor (l : List α) :
      (l.map (fun k => x.2.natAbs*y.2.natAbs*w k x.1 y.1)).sum=
      x.2.natAbs*y.2.natAbs*(l.map (fun k => w k x.1 y.1)).sum := by
    induction l with
    | nil => simp
    | cons k l ih => simp only [List.map_cons,List.sum_cons,ih,Nat.mul_add]
  rw [factor,Nat.mul_assoc C,Nat.mul_comm C]
  exact Nat.mul_le_mul_left _ (each _ _)

private theorem atMostOne {α : Type} (ks : List α) (test : α → Prop)
    [DecidablePred test] (apart : ks.Pairwise (fun a b => test a → ¬test b)) :
    (ks.map (fun k => if test k then 1 else 0)).sum≤1 := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    obtain ⟨off,rest⟩ := List.pairwise_cons.mp apart
    rw [List.map_cons,List.sum_cons]
    by_cases yes : test k
    · have none (l : List α) (no : ∀ a∈l, ¬test a) :
          (l.map (fun a => if test a then 1 else 0)).sum=0 := by
        induction l with
        | nil => rfl
        | cons a l ih =>
          rw [List.map_cons,List.sum_cons,if_neg (no a (by simp)),Nat.zero_add]
          exact ih (fun b hb => no b (by simp [hb]))
      rw [if_pos yes,none ks (fun a ha => off a ha yes)]
      exact Nat.le_refl 1
    · rw [if_neg yes,Nat.zero_add]
      exact ih rest

theorem coarse (h : Nat) (ks : List Nat) (xs ys : List Event)
    (distinct : (ks.map (fun k => k/h)).Nodup) :
    (ks.map (fun k => mass h k xs ys)).sum ≤ 2*sumAbs xs*sumAbs ys := by
  apply bounded (fee h)
  intro i j
  let target := i/h+j/h
  let one := fun z k : Nat => if k/h=z then 1 else 0
  have tight (z : Nat) : (ks.map (one z)).sum≤1 := by
    apply atMostOne ks (fun k => k/h=z)
    have pair : ks.Pairwise (fun a b => a/h ≠ b/h) := List.pairwise_map.mp distinct
    exact pair.imp (fun a ha hb => a (ha.trans hb.symm))
  have split (k : Nat) : fee h k i j=one target k+one (target+1) k := by
    unfold fee one target
    split <;> split <;> split <;> omega
  rw [List.map_congr_left (fun k (_ : k∈ks) => split k),add]
  exact Nat.add_le_add (tight _) (tight _)

abbrev Interval := Nat × Nat

def within (p : Interval) (z : Nat) : Prop := p.1≤z ∧ z<p.2

def Disjoint (bins : List Interval) : Prop :=
  bins.Pairwise (fun p q => ∀ z, within p z → ¬within q z)

def fineMass (p : Interval) (xs ys : List Event) : Nat :=
  charge (fun a i j => if a.1≤i+j ∧ i+j<a.2 then 1 else 0) p xs ys

theorem fine (bins : List Interval) (xs ys : List Event) (apart : Disjoint bins) :
    (bins.map (fun p => fineMass p xs ys)).sum≤sumAbs xs*sumAbs ys := by
  rw [←Nat.one_mul (sumAbs xs)]
  apply bounded (fun (p : Interval) i j => if p.1≤i+j ∧ i+j<p.2 then 1 else 0)
  intro i j
  apply atMostOne bins (fun p => p.1≤i+j ∧ i+j<p.2)
  exact List.Pairwise.imp (fun a => a (i+j)) apart

#print axioms bounded
#print axioms coarse
#print axioms fine
end BucketBudget
