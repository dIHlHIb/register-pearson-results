import ShapeBids
namespace RegisterLimit.Readout
open RegisterLimit.Weighted
variable {s t u v : List Row} {f g : Row} {x y a d z : Int} {b c : Bool}
variable {n m k : Nat}


structure Stable (C : Cuts f) (b k : Bool) : Prop where
  zero : Chosen b f
  reverse : ∀ i, i≤3 → C.back i=xor b k
  middle : ∀ i, 1≤i → i≤3 → C.tag i=b
  normal : ∀ i, i≤4 → C.slack i≤2 → C.tag i=b

variable {C : Cuts f} {k' : Bool}
theorem altBit {x y : Bool} (n : x≠y) : x=(!y) := by
  revert n;cases x <;> cases y <;> decide

theorem Ordered.stable (h : Ordered f) (e : ¬Extra k' f) :
    ∃ C : Cuts f, ∃ b, Stable C b k' := by
  obtain ⟨t⟩ := h.cuts
  obtain ⟨b,p⟩ := t.someCell
  have a (i) (u : i≤4) (v : t.slack i≤2) : t.tag i=b := by
    apply Classical.byContradiction;intro n
    have m := t.cell i u
    rw [altBit n] at m
    exact e ⟨_,p,.inl (m.down (by omega))⟩
  have r (i) (u : i≤3) : t.back i=xor b k' := by
    apply Classical.byContradiction;intro n
    have m := t.revEdge i u
    rw [altBit n] at m
    exact e ⟨_,p,.inr (.inl m)⟩
  refine ⟨t,b,p,r,?_,a⟩
  intro i l u
  by_cases w : t.slack i≤2
  · exact a i (by omega) w
  apply Classical.byContradiction;intro n
  have o := t.hi (i-1) (by omega)
  have g := t.lo (i+1) (by omega)
  have L := t.adj (i-1) (by omega)
  rw [Nat.sub_add_cancel l] at L
  have U := t.adj i u
  apply e
  refine ⟨_,p,.inr (.inr (Bid.single o.1 g.1 (by rw [o.2,g.2];omega) ?_ ?_))⟩
  · have z := r (i-1) (by omega)
    have y := r i u
    have m := altBit n
    unfold Cuts.back at z y;unfold Cuts.tag at m
    rw [Nat.sub_add_cancel l] at z
    have eq : xor (f.bit (t.H (i-1))) (f.bit (t.L (i+1))) =
        xor (xor (f.bit (t.H (i-1))) (f.bit (t.L i)))
          (xor (xor (f.bit (t.H i)) (f.bit (t.L i))) (xor (f.bit (t.H i)) (f.bit (t.L (i+1))))) := by
      cases f.bit (t.H (i-1)) <;> cases f.bit (t.L (i+1)) <;> cases f.bit (t.H i) <;> cases f.bit (t.L i) <;> rfl
    rw [eq,z,m,y];cases b <;> cases k' <;> rfl
  unfold Cuts.slack at w;omega

namespace Stable
variable (h : Stable C b c)

theorem link (h : Stable C b c) (i) (v : i≤3) (l : C.tag i=b) (u : C.tag (i+1)=b) :
    C.fwd i=xor b c := by
  have k := h.reverse i v
  unfold Cuts.back at k;unfold Cuts.tag at l u;unfold Cuts.fwd
  rw [←k]
  have a : xor (f.bit (C.H (i+1))) (f.bit (C.L i)) =
      xor (xor (f.bit (C.H i)) (f.bit (C.L (i+1))))
        (xor (xor (f.bit (C.H (i+1))) (f.bit (C.L (i+1)))) (xor (f.bit (C.H i)) (f.bit (C.L i)))) := by
    cases f.bit (C.H (i+1)) <;> cases f.bit (C.L i) <;> cases f.bit (C.H i) <;> cases f.bit (C.L (i+1)) <;> rfl
  rw [a,u,l];simp

theorem forward (h : Stable C b c) (i) (l : i≤3) (u : C.slack i+C.slack (i+1)≤2) :
    Bid [f] 1 (xor b c) (103-C.slack i-C.slack (i+1)) := by
  have := C.nonneg i (by omega);have := C.nonneg (i+1) (by omega)
  rw [←h.link i l (h.normal i (by omega) (by omega)) (h.normal (i+1) (by omega) (by omega))]
  exact C.edge i l

theorem one (h : Stable C b c) : Bid [f] 1 (xor b c) 101 := by
  obtain ⟨i,l,u⟩ := C.cheap
  exact (h.forward i l u).down (by omega)
end Stable


#print axioms Ordered.stable
end RegisterLimit.Readout
