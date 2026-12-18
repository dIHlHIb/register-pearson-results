import MotifSum
namespace TripleSearch.Frame
open BlockError Coherent CorrelationKernel
open Ledger MarginRaw PatternBound Trace
open Universal


abbrev Point := Int × Int

def Base : Point := (1,0)
def quadrant (p : Point) := 0≤p.1 ∧ 0≤p.2
def qualifies (p : Point) (a b : Int) := 0<p.1 ∧ p.2*b≤p.1*a
def precedes (p r : Point) := p.2*r.1≤p.1*r.2

theorem transitive {p r s : Point} (h : precedes p r) (q : precedes r s)
    (p0 : 0<p.1) (r0 : 0<r.1) (s0 : 0<s.1) : precedes p s := by
  unfold precedes at *
  apply Int.le_of_mul_le_mul_left _ r0
  calc
    _ = p.2*r.1*s.1 := by ac_rfl
    _ ≤ p.1*r.2*s.1 := Int.mul_le_mul_of_nonneg_right h (by omega)
    _ = p.1*(r.2*s.1) := by ac_rfl
    _ ≤ p.1*(r.1*s.2) := Int.mul_le_mul_of_nonneg_left q (by omega)
    _ = _ := by ac_rfl

theorem cutExists (l : List Point) (a b : Int) (h : 0≤a) :
    ∃ r∈Base::l, qualifies r a b ∧ ∀ p∈l, qualifies p a b → precedes p r := by
  induction l with
  | nil => exact ⟨Base,by simp,by simp [qualifies,Base,h],by simp⟩
  | cons p l ih =>
    obtain ⟨r,f,u,v⟩ := ih
    by_cases t : qualifies p a b ∧ ¬precedes p r
    · have s : precedes r p := by
        unfold precedes at *
        rw [Int.mul_comm r.2,Int.mul_comm r.1];omega
      refine ⟨p,by simp,t.1,?_⟩
      intro q i j
      rcases List.mem_cons.mp i with y|y
      · subst q;unfold precedes;rw [Int.mul_comm];exact Int.le_refl _
      exact transitive (v _ y j) s j.1 u.1 t.1.1
    refine ⟨r,?_,u,?_⟩
    · simp only [List.mem_cons] at *
      rcases f with y | y
      · exact Or.inl y
      exact Or.inr (Or.inr y)
    intro q i j
    rcases List.mem_cons.mp i with y|y
    · subst q;exact Classical.byContradiction (fun z => t ⟨j,z⟩)
    exact v _ y j

def pick (p r : Point) : Point :=
  if p.2*r.1≤p.1*r.2 then (p.1,0) else (0,p.2)

theorem correctCut (a b : Int) (b0 : 0≤b) {p r : Point} (u : qualifies r a b)
    (q : quadrant p) (v : qualifies p a b → precedes p r) :
    max (p.1*a) (p.2*b)=(pick p r).1*a+(pick p r).2*b := by
  obtain ⟨r0,f⟩ := u
  unfold pick;split
  next h =>
    have t : p.2*b≤p.1*a := by
      apply Int.le_of_mul_le_mul_left _ r0
      calc
        _ = p.2*r.1*b := by ac_rfl
        _ ≤ p.1*r.2*b := Int.mul_le_mul_of_nonneg_right h b0
        _ = p.1*(r.2*b) := by ac_rfl
        _ ≤ p.1*(r.1*a) := Int.mul_le_mul_of_nonneg_left f q.1
        _ = _ := by ac_rfl
    simp [Int.max_eq_left t]
  next h =>
    have t : p.1*a≤p.2*b := by
      have s := Int.mul_nonneg q.2 b0
      by_cases k : 0<p.1
      · exact Int.le_of_not_gt (fun z => h (v ⟨k,Int.le_of_lt z⟩))
      rw [show p.1=0 by have := q.1;omega,Int.zero_mul];exact s
    simp [Int.max_eq_right t]

#print axioms cutExists
#print axioms correctCut
end TripleSearch.Frame
