import ShortCut
namespace TripleSearch.Frame
open BlockError Coherent CorrelationKernel
open Ledger MarginRaw PatternBound Trace
open Universal


def support (l : List Point) (a b : Int) :=
  (l.map (fun p => max (p.1*a) (p.2*b))).sum

def firstBill (l : List Point) (r : Point) :=
  (l.map (fun p => (pick p r).1)).sum

def lastBill (l : List Point) (r : Point) :=
  (l.map (fun p => (pick p r).2)).sum

theorem linearSupport (l : List Point) (a b : Int) (a0 : 0≤a) (b0 : 0≤b)
    (h : ∀ p∈l, quadrant p) :
    ∃ r∈Base::l, support l a b=firstBill l r*a+lastBill l r*b := by
  obtain ⟨r,k,u,v⟩ := cutExists l a b a0
  refine ⟨r,k,?_⟩
  clear k
  induction l with
  | nil => simp [support,firstBill,lastBill]
  | cons p l ih =>
    have g := ih (fun _ j => h _ (by simp [j])) (fun _ j => v _ (by simp [j]))
    unfold support firstBill lastBill at *
    rw [List.map_cons,List.sum_cons,g,List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,
      correctCut _ _ b0 u (h p (by simp)) (v p (by simp)),Int.add_mul,Int.add_mul]
    omega

def targetSq (m : Int) := if m<7 then (841:Int)^2 else (827:Int)^2

def restricted (l : List Point) (m e k : Int) (r : Point) :=
  let u := firstBill l r
  let v := lastBill l r
  1000000*(e*(u*u)+m*(v*v))≤targetSq m*(k*k)*(m*e)

instance (l : List Point) (m e k : Int) (r : Point) : Decidable (restricted l m e k r) := by
  unfold restricted;infer_instance

theorem leFromEq {a b : Int} (p : a=b) : a≤b := by omega

theorem shortBudget (l : List Point) (m e k a b : Int) (u : 0<m) (v : 0<e)
    (a0 : 0≤a) (b0 : 0≤b) (h : ∀ p∈l, quadrant p)
    (cert : ∀ r∈Base::l, restricted l m e k r) :
    1000000*(support l a b*support l a b)≤targetSq m*(k*k)*(m*(a*a)+e*(b*b)) := by
  obtain ⟨r,t,s⟩ := linearSupport _ _ _ a0 b0 h
  let x := firstBill l r
  let y := lastBill l r
  have q := Int.mul_pos u v
  have A := Int.mul_nonneg (Int.le_of_lt u) (RampEnergy.sqn a)
  have B := Int.mul_nonneg (Int.le_of_lt v) (RampEnergy.sqn b)
  have c := Lag.glue (m*e) (e*(x*x)) (m*(y*y)) _ _ (x*a) (y*b) q
    (Int.mul_nonneg (by omega) (RampEnergy.sqn x)) (Int.mul_nonneg (by omega) (RampEnergy.sqn y))
    A B (leFromEq (by ac_rfl)) (leFromEq (by ac_rfl))
  have d := Int.mul_le_mul_of_nonneg_left c (by decide : (0:Int)≤1000000)
  rw [←Int.mul_assoc 1000000 (e*(x*x)+m*(y*y))] at d
  have z := Int.le_trans d (Int.mul_le_mul_of_nonneg_right (cert r t) (Int.add_nonneg A B))
  rw [s]
  apply Int.le_of_mul_le_mul_left _ q
  apply Int.le_trans _ (Int.le_trans z _)
  · apply leFromEq;unfold x y;ac_rfl
  · apply leFromEq;ac_rfl

#print axioms linearSupport
#print axioms shortBudget
end TripleSearch.Frame
