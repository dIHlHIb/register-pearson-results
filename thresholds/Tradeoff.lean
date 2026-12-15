import OptSize
namespace GridCost
variable {w : Nat} [NeZero w] {s : List (Gate w)} {g : Gate w}
variable {A B t i j k a b u v : Nat}

def Opt (w i j m : Nat) [NeZero w] :=
  (∃ s : List (Gate w), s.length=i+j+2 ∧ Solves s (i+2) (j+2) ∧ size s=m) ∧
  (∀ s : List (Gate w), s.length=i+j+2 → Solves s (i+2) (j+2) → m≤size s)

theorem tradeoff (ij : i≤j) :
    Opt w i j ((i+2)*(j+2)+(i+2-w)) ↔ (i+2-w)*(j+2-w)+(i+2-w)+1≤w := by
  rw [←sortedExact ij]
  constructor
  · rintro ⟨⟨s,l,h,_⟩,_⟩;exact ⟨s,l,h⟩
  intro ok
  obtain ⟨s,l,c,h⟩ := best ij ok
  exact ⟨⟨s,l,h,c⟩,fun _ len p => sizeLower p (by omega) (by omega) (by omega)⟩

theorem criterion (ij : i≤j) :
    Feasible w i j ↔ (i+3-w)*(j+3-w)≤j+2 := by
  rw [sortedExact ij]
  by_cases h : i+2<w
  · rw [show i+2-w=0 by omega,show i+3-w=0 by omega,Nat.zero_mul,Nat.zero_mul];omega
  rw [show i+3-w=i+2-w+1 by omega,show j+3-w=j+2-w+1 by omega,
      Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one]
  omega

/-- r is the largest nonnegative integer satisfying r*(r+j-i) ≤ j+2. -/
theorem rootWidth {r : Nat} (ij : i≤j)
    (l : r*(r+(j-i))≤j+2) (u : j+2<(r+1)*(r+1+(j-i))) :
    Feasible w i j ↔ i+3-r≤w := by
  rw [criterion ij]
  constructor
  · intro p
    by_cases h : i+3-r≤w
    · exact h
    have := Nat.mul_le_mul (by omega : r+1≤i+3-w) (by omega : r+1+(j-i)≤j+3-w)
    omega
  intro h
  by_cases small : i+3≤w
  · rw [show i+3-w=0 by omega,Nat.zero_mul];omega
  exact Nat.le_trans (Nat.mul_le_mul (by omega : i+3-w≤r) (by omega : j+3-w≤r+(j-i))) l

/-- 2*(i+1) input bits. All ties are unconstrained. -/
theorem majority {r : Nat} (l : r*r≤i+2) (u : i+2<(r+1)*(r+1)) :
    Feasible w i i ↔ i+3-r≤w := by
  exact rootWidth (Nat.le_refl i) (by simpa using l) (by simpa using u)

theorem family (b : Nat) (h : 2≤b) :
    ¬Feasible (2*b+2) (2*b+2) (3*b) ∧ Feasible (2*b+3) (2*b+2) (3*b) := by
  rw [sortedExact (by omega : 2*b+2≤3*b),sortedExact (by omega : 2*b+2≤3*b)]
  rw [show 2*b+2+2-(2*b+2)=2 by omega,show 2*b+2+2-(2*b+3)=1 by omega]
  omega

example : ¬Feasible 6 6 6 := by rw [exactWidth]; decide
example : Opt 7 6 6 65 := (tradeoff (w:=7) (by decide : 6≤6)).mpr (by decide)
example : Opt 8 6 6 64 := (tradeoff (w:=8) (by decide : 6≤6)).mpr (by decide)

#print axioms tradeoff
#print axioms rootWidth
#print axioms majority
#print axioms family

end GridCost
