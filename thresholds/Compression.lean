import Interior
namespace GridCost
variable {n k i j w : Nat} {H F : Nat → Nat}
variable {G : Nat → Nat}

def Below (n : Nat) (H G : Nat → Nat) := ∀ i, i≤n → H i≤G i

/-- A coarsening keeps some of the old run starts. It fills each merged
    group with the height of the first column, not an arbitrary height. -/
structure Coarse (n : Nat) (H F : Nat → Nat) : Prop where
  valid : Valid n F
  covers : Below n H F
  tight : ∀ k, k≤n → headAt F k → F k=H k

  subset : ∀ k, k≤n → headAt F k → headAt H k

theorem Coarse.fill (c : Coarse n H F) (i : Nat) (l : i<n) (z : ¬headAt F (i+1)) :
    F (i+1)=F i := by
  have := c.valid.down i l
  simp [headAt,fall] at z
  omega

theorem Below.backwards (p : Below (n+1) H G) : Below n (back H) (back G) := by
  intro k l
  have := p k (by omega);have := p (k+1) (by omega);unfold back;omega

noncomputable def leftRun (G : Nat → Nat) (k : Nat) :=
  Classical.choose (leastNat (fun r => G r = G k) k rfl)

theorem leftSpec (g : Valid n G) (l : k≤n) :
    leftRun G k ≤ k ∧ G (leftRun G k) = G k ∧ headAt G (leftRun G k) := by
  let r := leftRun G k
  have e : G r=G k ∧ ∀ x, G x=G k → r≤x :=
    Classical.choose_spec (leastNat (fun r => G r=G k) k rfl)
  have u := e.2 k rfl
  refine ⟨u,e.1,?_⟩
  change headAt G r
  by_cases z : r=0
  · exact .inl z
  right
  refine ⟨by omega,?_⟩
  unfold fall
  rw [show r-1+1=r by omega]
  have := e.2 (r-1)
  have := g.ordered (by omega : r-1≤r) (by omega)
  by_cases a : G (r-1)=G k
  · have := e.2 _ a;omega
  omega

theorem leftOrder (g : Valid n G) (a : i≤n) (b : j≤n) (l : G j≤G i) :
    leftRun G i ≤ leftRun G j := by
  obtain ⟨u,e,_⟩ := leftSpec g a
  obtain ⟨v,d,_⟩ := leftSpec g b
  by_cases z : G i = G j
  · have f := (Classical.choose_spec (leastNat (fun r => G r=G i) i rfl)).2
    exact f _ (d.trans z.symm)
  by_cases r : leftRun G i≤leftRun G j
  · exact r
  have := g.ordered (by omega : leftRun G j≤leftRun G i) (by omega)
  omega

theorem rightExists (n : Nat) (H : Nat → Nat) (k : Nat) :
    ∃ r, k≤n → k≤r ∧ r≤n ∧ H r=H k ∧ ∀ x, x≤n → H x=H k → x≤r := by
  by_cases z : k≤n
  · obtain ⟨d,e,u⟩ := leastNat (fun d => H (n-d)=H k) (n-k)
      (by simp [Nat.sub_sub_self z])
    have := u (n-k) (by simp [Nat.sub_sub_self z])
    refine ⟨n-d,fun _ => ⟨by omega,by omega,e,?_⟩⟩
    intro x l a
    have := u (n-x) (by simpa [Nat.sub_sub_self l] using a)
    omega
  exact ⟨0,fun h => (z h).elim⟩

noncomputable def rightRun (n : Nat) (H : Nat → Nat) (k : Nat) :=
  Classical.choose (rightExists n H k)

theorem rightSpec (H : Nat → Nat) (l : k≤n) :
    k≤rightRun n H k ∧ rightRun n H k≤n ∧ H (rightRun n H k)=H k ∧
    ∀ x, x≤n → H x=H k → x≤rightRun n H k :=
  Classical.choose_spec (rightExists n H k) l

theorem rightOrder (h : Valid n H) (a : i≤n) (b : j≤n) (l : H j≤H i) :
    rightRun n H i ≤ rightRun n H j := by
  obtain ⟨_,u,e,_⟩ := rightSpec H a
  obtain ⟨_,v,d,f⟩ := rightSpec H b
  by_cases z : H i=H j
  · exact f _ u (e.trans z)
  by_cases r : rightRun n H i ≤ rightRun n H j
  · exact r
  have := h.ordered (by omega : rightRun n H j≤rightRun n H i) u;omega

noncomputable def mark (n : Nat) (H G : Nat → Nat) (k : Nat) :=
  leftRun G (rightRun n H k)

theorem markSpec (g : Valid n G) (H : Nat → Nat) (a : k≤n) :
    mark n H G k ≤ rightRun n H k ∧ G (mark n H G k)=G (rightRun n H k) ∧
      headAt G (mark n H G k) :=
  leftSpec g (rightSpec H a).2.1

theorem markOrder (h : Valid n H) (g : Valid n G) (a : i≤n) (b : j≤n) (l : H j≤H i) :
    mark n H G i ≤ mark n H G j :=
  leftOrder g (rightSpec H a).2.1 (rightSpec H b).2.1
    (g.ordered (rightOrder h a b l) (rightSpec H b).2.1)

end GridCost
