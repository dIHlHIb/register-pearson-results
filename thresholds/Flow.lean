import Width
namespace GridCost
variable {w : Nat} [NeZero w] {s : List (Gate w)} {g : Gate w}
variable {A B t i j k a b u v : Nat}

noncomputable def mass (s : List (Gate w)) (A B : Nat) :=
  cnt s.length (Edge s A B) + (s.length-A) + (s.length-B)

theorem massMax (s : List (Gate w)) (len : s.length≤A+B) : mass s A B≤s.length := by
  have x : cnt s.length (Edge s A B) ≤ min s.length A - (s.length-B) := by
    apply embed (fun k => k-(s.length-B))
    · intro k _ e
      have := e.1;have := e.2.1;omega
    intro i j _ _ u v e
    have := u.1;have := v.1;omega
  unfold mass;omega

theorem byStep (g : Gate w) (u : s.length+1≤A) (v : s.length+1≤B) :
    mass s A B + cnt (g::s).length (ends (Edge (g::s) A B)) ≤ mass (g::s) A B := by
  have x : cnt s.length (Edge s A B) + cnt (g::s).length (ends (Edge (g::s) A B))
      ≤ cnt (g::s).length (Edge (g::s) A B) := by
    apply Nat.le_trans (Nat.add_le_add_right (mono (Nat.le_succ _) _) _)
    apply disjLE
    · intro k _ e
      have := e.2.1
      exact propagate e 0 (by omega) (by omega) (by omega)
    · exact fun _ _ e => e.1
    intro k _ e z
    have := e.2.1
    exact z.2 (propagate e 1 (by omega) (by omega) (by omega))
  unfold mass
  simp only [List.length_cons] at *
  omega

theorem initial (h : Safe (g::s) A B) (u : s.length+1≤A) (v : s.length+1≤B) :
    mass s A B + (s.length+2) ≤ mass (g::s) A B + w := by
  have c := width h (by simp;omega)
  have := byStep (s:=s) g u v
  simp only [List.length_cons] at *
  omega

theorem coverLE {n m : Nat} {P Q : Nat → Prop} (f : Nat → Nat)
    (r : ∀ i, i<n → P i → ¬Q i → f i<m)
    (h : ∀ i j, i<n → j<n → P i → P j → ¬Q i → ¬Q j → f i=f j → i=j) :
    cnt n P ≤ cnt n Q + m := by
  have e : cnt n (fun i => P i ∧ ¬Q i) ≤ m := by
    apply embed f
    · exact fun i u v => r i u v.1 v.2
    exact fun i j a b u v => h i j a b u.1 v.1 u.2 v.2
  apply Nat.le_trans _ (Nat.add_le_add_left e _)
  clear e h r f
  induction n with
  | zero => simp [cnt]
  | succ n ih =>
    simp only [cnt]
    by_cases u : P n <;> by_cases v : Q n <;> simp [u,v] <;> omega

theorem sharpFlow (g : Gate w) (s : List (Gate w)) (A B : Nat) :
    mass s A B + cnt s.length (ends (Edge s A B)) ≤ mass (g::s) A B := by
  let F (k : Nat) := Edge s A B k ∨ (0<k ∧ Edge s A B (k-1))
  have old : cnt s.length (Edge s A B) + cnt s.length (ends (Edge s A B))
      ≤ cnt (s.length+1) F := by
    rw [←shifted (ends (Edge s A B))]
    apply Nat.le_trans (Nat.add_le_add_right (mono (Nat.le_succ _) _) _)
    apply disjLE
    · exact fun k _ z => .inl z
    · exact fun k _ z => .inr ⟨z.1,z.2.1⟩
    intro k _ e z
    apply z.2.2
    rw [show k-1+1=k by omega];exact e
  have boundary (k) (u : F k) (v : ¬ Edge (g::s) A B k) :
      (B≤s.length ∧ k=s.length-B) ∨ (A≤s.length ∧ k=A) := by
    rcases u with u|⟨z,u⟩
    · have := u.1;have := u.2.1
      by_cases a : s.length+1-B≤k
      · exact (v (propagate u 0 (by omega) a (by omega))).elim
      omega
    have := u.1;have := u.2.1
    by_cases a : k<A
    · have e : Edge (g::s) A B (k-1+1) :=
        propagate u 1 (by omega) (by omega) (by omega)
      rw [show k-1+1=k by omega] at e
      exact (v e).elim
    omega
  have new : cnt (s.length+1) F ≤ cnt (s.length+1) (Edge (g::s) A B) +
      ((s.length+1-A-(s.length-A))+(s.length+1-B-(s.length-B))) := by
    apply coverLE (fun k => if k=A then 0 else s.length+1-A-(s.length-A))
    · intro k _ u v
      have := boundary k u v
      split <;> omega
    intro i j _ _ a b c d e
    have := boundary i a c;have := boundary j b d
    split at e <;> split at e <;> omega

  unfold mass;rw [List.length_cons];omega

theorem flow (g : Gate w) (h : Safe s A B) (len : s.length ≤ A+B) :
    mass s A B + (min s.length A + 1 - (s.length-B)) ≤ mass (g::s) A B + w := by
  have := sharpFlow g s A B
  have := width h len
  omega

#print axioms flow

end GridCost
