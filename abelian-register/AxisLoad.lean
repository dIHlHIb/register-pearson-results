import AxisChart
namespace RegisterLimit
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero cancel)
open Slope (mul mul_add cancelR delta delta_spec delta_eq)
variable {G : Type} [Group G] {S : G → Prop} {u j k : Nat} {g x y : G}
variable {l : List G}

theorem countOne {α : Type} [DecidableEq α] (x : α) {s : List α} (nd : s.Nodup) :
    s.count x = (if x∈s then 1 else 0) := by
  induction s with
  | nil => simp
  | cons y s ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp nd
    by_cases hy : y = x
    · subst y; simp [List.count_cons, ih ht, hn]
    simp [List.count_cons, ih ht, hy, Ne.symm hy, beq_iff_eq]

theorem isumPerm {s t : List Int} (h : s.Perm t) : s.sum=t.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap _ _ _ => simp; omega
  | trans _ _ h k => exact h.trans k

theorem addTotals {α : Type} (r : List α) (f v w : α → Int) (z : Int)
    (h : ∀ x∈r, f x+v x=w x+z) :
    (r.map f).sum+(r.map v).sum=(r.map w).sum+r.length*z := by
  induction r with
  | nil => simp
  | cons x r ih =>
    have a := h x (by simp)
    have := ih (fun y hy => h y (by simp [hy]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Int.natCast_succ,Int.add_mul,Int.one_mul]
    omega

theorem totalBound {α : Type} (r : List α) (f : α → Int) (u : Nat)
    (h : ∀ x∈r, (f x).natAbs≤u) : ((r.map f).sum).natAbs ≤ r.length*u := by
  induction r with
  | nil => simp
  | cons x r ih =>
    have a := h x (by simp)
    have := ih (fun y hy => h y (by simp [hy]))
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]; omega

namespace Net
noncomputable def load (g : G) (l : List G) (u : Nat) (x : G) : Int :=
  (l.map (num g l u x)).sum
local notation "P" => dest g l u
local notation "D" => num g l u
local notation "Q" => load g l u

variable (p : Net S g u l)
include p

theorem perm (r : Ball S u x) : (l.map (P x)).Perm l := by
  classical
  have nd : (l.map (P x)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ p.nd
    intro v w hv hw h eq
    exact h ((p.back r hv).symm.trans ((congrArg (P (-x)) eq).trans (p.back r hw)))
  apply List.perm_iff_count.mpr
  intro v
  have e : v ∈ l.map (P x) ↔ v ∈ l := by
    constructor
    · intro h
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
      exact (p.entrySpec r hy).1
    intro h
    exact List.mem_map.mpr ⟨_,(p.entrySpec (r.neg p.sym) h).1,by
      have := p.back (r.neg p.sym) h; rwa [oppOpp] at this⟩
  simp only [countOne _ nd,countOne _ p.nd,e]

theorem loadBound (r : Ball S u x) : (Q x).natAbs≤l.length*(3*u) :=
  totalBound l _ _ (fun _ h => (p.entrySpec r h).2.1)

theorem propagate {s : G} (hs : Ball S u s) (hx : x∈l) (hy : y∈l)
    {z : Int} (hz : z.natAbs≤3*u) (e : s+x=y+shift g z) :
    Q s + Q x = Q y + l.length*z := by
  have t := addTotals l (D s) (fun v => D x (P s v)) (D y) z (by
    intro v hv
    obtain ⟨j,hj,f⟩ := p.entrySpec hs hv
    obtain ⟨k,hk,b⟩ := p.entrySpec (p.fit _ hx) j
    obtain ⟨w,hw,c⟩ := p.entrySpec (p.fit _ hy) hv
    have eq : P x (P s v) + shift g (D s v + D x (P s v)) =
        P y v + shift g (D y v + z) := by
      rw [Int.add_comm (D s v),shiftAdd,shiftAdd,←add_assoc,←b,add_assoc,←f,
          ←add_assoc,add_comm x,e,add_assoc,add_comm (shift g z),←add_assoc,c,add_assoc]
    exact (separate p.axis p.sep k w (by omega) eq).2)
  have a := isumPerm ((p.perm hs).map (D x))
  rw [List.map_map] at a
  unfold Function.comp at a
  unfold load
  rw [←a]; exact t
end Net
#print axioms Net.propagate
end RegisterLimit
