import PeakFinite
namespace TripleSearch

namespace Edges
open Bulk

def words : List (List Bool) := [
  [false,false,false,false,false,false,true,false,false,false,false,false,false],
  [false,false,false,false,false,false,true,false,false,false,false,false,true],
  [false,false,false,false,false,false,true,true,true,true,true,true],
  [false,false,false,false,false,true,false,false,false,false,true],
  [false,false,false,false,false,true,false,false,false,true],
  [false,false,false,false,false,true,false,false,true],
  [false,false,false,false,false,true,false,true],
  [false,false,false,false,false,true,true,false],
  [false,false,false,false,false,true,true,true,false],
  [false,false,false,false,false,true,true,true,true,false],
  [false,false,false,false,false,true,true,true,true,true,false]]

def blocked (w : List Bool) :=
  words.any fun v => (w.take v.length==v) || ((w.drop 1).take v.length==v)

set_option maxHeartbeats 1500000 in
theorem six : ∀ a b c d e f : Bool,
    blocked [false,false,false,false,false,false,true,a,b,c,d,e,f]=true :=
  by decide +kernel

def allowed (N : Nat) (x : Stream) :=
  ∀ i : Nat, 6≤i → i+6<N →
    blocked [x (i-6),x (i-5),x (i-4),x (i-3),x (i-2),x (i-1),
      x i,x (i+1),x (i+2),x (i+3),x (i+4),x (i+5),x (i+6)]=false

theorem propagate (N : Nat) (x : Stream) (ok : allowed N x)
    (start : ∀ j, j<6 → j<N → x j=false) :
    ∀ i, i+6<N → x i=false := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    by_cases e : i<6
    · exact start i e (by omega)
    have q := ok i (by omega) hi
    rw [ih (i-6) (by omega) (by omega),ih (i-5) (by omega) (by omega),
      ih (i-4) (by omega) (by omega),ih (i-3) (by omega) (by omega),
      ih (i-2) (by omega) (by omega),ih (i-1) (by omega) (by omega)] at q
    cases h : x i with
    | false => rfl
    | true => rw [h,six] at q; contradiction

def endSet (N : Nat) := (List.range (min 6 N)) ++
  (List.range (min 6 (N-min 6 N))).map (fun j => N-1-j)

theorem budget (N : Nat) : (endSet N).length≤12 := by
  simp only [endSet,List.length_append,List.length_map,List.length_range];omega

theorem probeEnds (N i : Nat) :
    i∈endSet N ↔ i<N ∧ (i<6 ∨ i+6≥N) := by
  simp only [endSet,List.mem_append,List.mem_map,List.mem_range]
  constructor
  · rintro (p|⟨j,a,b⟩) <;> omega
  · rintro ⟨_,a|b⟩
    · left;omega
    · by_cases e : i<6
      · left;omega
      exact Or.inr ⟨N-1-i,by omega,by omega⟩

theorem twelve (N : Nat) (x : Stream) (ok : allowed N x) :
    (endSet N).any x=true ↔ ∃ i, i<N ∧ x i=true := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨i,hi,v⟩
    exact ⟨i,((probeEnds N i).mp hi).1,v⟩
  · rintro ⟨i,hi,v⟩
    by_cases h : ∃ j, j<6 ∧ j<N ∧ x j=true
    · obtain ⟨j,e,g,u⟩ := h
      exact ⟨j,(probeEnds _ _).mpr ⟨g,Or.inl e⟩,u⟩
    have s (j : Nat) (a : j<6) (b : j<N) : x j=false := by
      cases e : x j with
      | false => rfl
      | true => exact False.elim (h ⟨j,a,b,e⟩)
    have m : i+6≥N := by
      by_cases q : i+6<N
      · rw [propagate N x ok s i q] at v;contradiction
      omega
    exact ⟨i,(probeEnds _ _).mpr ⟨hi,Or.inr m⟩,v⟩

#print axioms six
#print axioms propagate
#print axioms budget
#print axioms probeEnds
#print axioms twelve
end Edges
end TripleSearch
