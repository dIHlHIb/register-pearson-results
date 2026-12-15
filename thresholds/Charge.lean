import Interior
namespace GridCost
variable {n k i j w : Nat} {H F : Nat → Nat}
variable [NeZero w] {s : List (Gate w)} {g : Gate w}

/-- Layers before the last whose zero-column height is at least two. -/
noncomputable def active : List (Gate w) → Nat
  | [] => 0
  | _::s => active s + min 1 (floorZ s 0-1)

theorem budget (s : List (Gate w)) :
    volume s ≤ active s*(w-2) ∧
    active s + min 2 (floorZ s 0) ≤ s.length ∧
    s.length + min 1 (floorZ s 0-1) + volume s + active s + used s ≤ size s := by
  induction s with
  | nil =>
    have z := lastZero ([] : List (Gate w))
    rw [List.length_nil] at z
    simp [z,volume,total,active,size]
  | cons g s ih =>
    have := child g s 0
    have := basic s
    have := capUsed s
    have := innerStep g s
    rw [active,size,List.length_cons]
    by_cases l : floorZ s 0<2
    · have := shallow s l
      rw [show min 1 (floorZ s 0-1)=0 by omega,Nat.add_zero];omega
    rw [show min 1 (floorZ s 0-1)=1 by omega,Nat.succ_mul];omega

theorem charge (h : Solves s (i+2) (j+2)) (hJ : 0<j) :
    ∃ r, i*j ≤ r*(w-2) ∧ r+2≤s.length ∧ s.length+3+i*j+r ≤ size s := by
  have := innerArea h
  have := atMost h (Nat.zero_le i)
  have := basic s
  have := budget s
  exact ⟨active s,by omega,by omega,by omega⟩

theorem threeLower {p : List (Gate 3)} (h : Solves p (i+2) (j+2)) (hJ : 0<j) :
    i*j+2≤p.length ∧ p.length+3+2*(i*j)≤size p := by
  obtain ⟨r,a,b,c⟩ := charge h hJ
  simp at a;omega

#print axioms charge
#print axioms threeLower
end GridCost
