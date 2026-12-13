import BufferedGate
import Quadratic
import OutputBudget

/-! An unbounded family requiring m² intervals even when the true
unnormalized centered inner product can be perturbed by ±1. -/
namespace MarginFamily
open Placed Combined Buffered Quadratic

def accepted (m k : Nat) (hs : List Nat) (z : Int) :=
  perturbedTest (width m 10) k (text (expand false (zeroRows m)))
    (pattern (expand true (zeroRows m)) hs) z

def shrink (xs : List (Nat × Nat)) := xs.map (fun p => ((p.1+9)/10,p.2/10))

private theorem coveredShrink (xs : List (Nat × Nat)) (i : Nat) :
    covered (shrink xs) i ↔ covered xs (10*i) := by
  constructor
  · rintro ⟨e,mem,l,h⟩
    obtain ⟨p,pe,rfl⟩ := List.mem_map.mp mem
    exact ⟨p,pe,by dsimp at l; omega,by dsimp at h; omega⟩
  · rintro ⟨p,mem,l,h⟩
    refine ⟨_,List.mem_map.mpr ⟨p,mem,rfl⟩,?_,?_⟩ <;> dsimp <;> omega

theorem family (m : Nat) (mp : 0<m) :
    ∃ hs : List Nat, hs.length≤(width m 10).log2+21856 ∧
      (∀ k, k≤span m 10 → ∀ z : Int, -1≤z → z≤1 →
        (accepted m k hs z ↔ ∃ j, j<m*m ∧ k=j*5120)) ∧
      ∀ xs : List (Nat × Nat),
        (∀ k, k≤span m 10 → (covered xs k ↔ accepted m k hs 0)) → m*m≤xs.length := by
  obtain ⟨hs,_,_,_,size,good⟩ := allWindows m 1 0 mp (by decide) (by decide)
  have rule (k : Nat) (hk : k≤span m 10) (z : Int) (lo : -1≤z) (hi : z≤1) :
      accepted m k hs z ↔ ∃ j, j<m*m ∧ k=j*5120 := by
    have g := good (zeroRows m) (zeroRows m) k hk z lo hi
    refine g.trans ?_
    constructor
    · rintro ⟨p,eq,_⟩
      have small := Alignments.offset_lt (S:=1) (by decide) p
      exact ⟨Alignments.rank p,by simpa [Alignments.offset] using small,eq⟩
    · rintro ⟨j,lt,rfl⟩
      obtain ⟨p,eq,_⟩ := (hitSlots m (j*512) mp).mpr ⟨j,lt,rfl⟩
      change j*512=Alignments.rank p*512 at eq
      exact ⟨p,by change j*5120=Alignments.rank p*5120; omega,by change 0≤0; omega⟩
  refine ⟨hs,size,rule,?_⟩
  intro xs repr
  have whole : m*m≤(shrink xs).length := by
    apply intervalsLower
    intro i hi
    have hk : 10*i≤span m 10 := by change 10*i≤m*m*5120; omega
    rw [coveredShrink,repr _ hk,rule _ hk _ (by decide) (by decide)]
    unfold slots
    constructor
    · rintro ⟨j,lt,eq⟩; exact ⟨j,lt,by omega⟩
    · rintro ⟨j,lt,eq⟩; exact ⟨j,lt,by omega⟩
  simpa [shrink] using whole
#print axioms family
end MarginFamily
