import Necessary
import Offset
namespace GridCost
variable {w : Nat} [NeZero w] {s : List (Gate w)} {g : Gate w}
variable {A B t i j k a b u v : Nat}

/-- False up to i ones, true up to j zeros. Exactly one weight is free. -/
def Feasible (w i j : Nat) [NeZero w] :=
  ∃ s : List (Gate w), s.length=i+j+2 ∧ Solves s (i+2) (j+2)

def invert (g : Gate w) : Gate w := fun q x => g q (!x)
def mirror (s : List (Gate w)) := s.map invert
omit [NeZero w] in
@[simp] theorem revLen (s : List (Gate w)) : (mirror s).length=s.length := List.length_map _
omit [NeZero w] in
@[simp] theorem twice (s : List (Gate w)) : mirror (mirror s)=s := by
  have h : (invert (w:=w)) ∘ invert=id := by funext g q x;simp [invert]
  simp [mirror,List.map_map,h]

theorem Reach.rev {q : Fin w} (p : Reach s q i j) : Reach (mirror s) q j i := by
  induction p with
  | start => exact .start
  | @one g _ _ _ _ _ ih => exact Reach.zero (g:=invert g) ih
  | @zero g _ _ _ _ _ ih => exact Reach.one (g:=invert g) ih

theorem reflect (h : Feasible w i j) : Feasible w j i := by
  obtain ⟨s,l,p⟩ := h
  refine ⟨mirror s,by rw [revLen,l,Nat.add_comm i],separation.mpr ?_⟩
  intro q x y c d u v e f
  have l := u.rev
  have r := v.rev
  rw [twice] at l r
  exact separation.mp p q _ _ _ _ r l f e

theorem oneImpossible (h : Feasible w i j) : 2≤w := by
  obtain ⟨s,_,p⟩ := h
  obtain ⟨⟨q,u⟩,⟨r,v⟩⟩ := edges s
  have ne : q.val≠r.val := by
    intro e;have eq := Fin.ext e
    subst q
    exact separation.mp p r _ _ _ _ u v (by omega) (by omega)
  omega

theorem easy (lt : i+2<w) (j : Nat) : Feasible w i j := by
  have h : Diagram w (i+2) (j+2) (fun _ _ => False) := by
    constructor
    · exact fun _ _ e => e.elim
    · exact fun _ _ _ e => e.elim
    intro t u
    have := census (E:=fun _ => False) (H:=min t (i+2)) (L:=t-(j+2))
      (t:=t) (by omega) (by omega) (fun _ e => e.elim)
    omega
  exact compile h (by omega : i+j+2+2=i+2+(j+2))

theorem sortedExact (ij : i≤j) : Feasible w i j ↔
    (i+2-w)*(j+2-w)+(i+2-w)+1≤w := by
  by_cases lt : i+2<w
  · have eq : i+2-w=0 := by omega
    rw [eq,Nat.zero_mul];exact iff_of_true (easy lt j) (by omega)
  have li : i+2=w+(i+2-w) := by omega
  have lj : j+2=w+(j+2-w) := by omega
  constructor
  · intro ok
    have ww := oneImpossible ok
    obtain ⟨s,l,h⟩ := ok
    rw [li,lj] at h
    exact necessary h (by omega) (by omega) ww
  intro h
  have r := compile (leanDiagram (a:=i+2-w) (b:=j+2-w) h)
    (by omega : i+j+2+2=w+(i+2-w)+(w+(j+2-w)))
  rw [←li,←lj] at r
  exact r

theorem exactWidth : Feasible w i j ↔
    (i+2-w)*(j+2-w)+min (i+2-w) (j+2-w)+1≤w := by
  rcases Nat.le_total i j with h|h
  · rw [Nat.min_eq_left (by omega : i+2-w≤j+2-w)]
    exact sortedExact h
  rw [Nat.min_eq_right (by omega : j+2-w≤i+2-w),Nat.mul_comm]
  exact (show Feasible w i j ↔ Feasible w j i from ⟨reflect,reflect⟩).trans (sortedExact h)

#print axioms exactWidth

end GridCost
