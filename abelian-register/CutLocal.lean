import CutCarry
namespace RegisterLimit.Readout.Cut
open RegisterLimit.Weighted RegisterLimit.Binary
variable {s t u v : List Row} {f g : Row} {x y a d z M w r : Int} {b c : Bool}
variable {n m k i j Q : Nat}

def R (f : Row) (i : Nat) : Int := i-52*f.m i

def Small (f : Row) := ∀ i j, i≤255 → j≤255 → f.bit i=f.bit j → f.m i-f.m j≤3

def Pay (f : Row) (b : Bool) (v : Int) :=
  ∃ i j, i≤255 ∧ j≤255 ∧ xor (f.bit i) (f.bit j)=b ∧ v≤R f i-R f j

theorem noPay (p : ¬Pay f b x) (l : i≤255) (u : j≤255) (a : xor (f.bit i) (f.bit j)=b) :
    R f i-R f j<x :=
  Int.lt_of_not_ge fun g => p ⟨i,j,l,u,a,g⟩

theorem same (p : ¬Pay f false x) (l : i≤255) (u : j≤255) (a : f.bit i=f.bit j) :
    R f i-R f j<x ∧ R f j-R f i<x :=
  ⟨noPay p l u (by simp [a]),noPay p u l (by simp [a])⟩

theorem cross (p : ¬Pay f true x) (l : i≤255) (u : j≤255) (a : f.bit i≠f.bit j) :
    R f i-R f j<x ∧ R f j-R f i<x := by
  have g : xor (f.bit i) (f.bit j)=true := by revert a;cases f.bit i <;> cases f.bit j <;> decide
  exact ⟨noPay p l u g,noPay p u l (by rw [Bool.xor_comm,g])⟩

theorem sameHead (a : Small f) (p : ¬Pay f false x) (k : x≤50) (l : i≤49) :
    f.bit i=f.bit 0 ∧ f.m i=f.m 0 := by
  have b (j : Nat) (w : j≤49) : f.bit j=f.bit 0 := by
    have v (r : Nat) (l : r≤49) : f.bit r≠f.bit 255 := by
      intro h
      have := a 255 r (by decide) (by omega) h.symm
      have := same p (by omega) (by decide : 255≤255) h
      unfold R at *;omega
    exact (show ∀ a b c : Bool, a≠c → b≠c → a=b by decide) _ _ _ (v j w) (v 0 (by decide))
  refine ⟨b i l,?_⟩
  induction i with
  | zero => rfl
  | succ i ih =>
    have := same p (by omega) (by omega) ((b (i+1) l).trans (b i (by omega)).symm)
    have := ih (by omega)
    unfold R at *;omega

theorem floor49 (a : Small f) : Pay f false 49 := by
  apply Classical.byContradiction;intro h
  obtain ⟨l,u⟩ := sameHead a h (by decide) (i:=49) (by decide)
  have := same h (by decide) (by decide) l
  unfold R at *;omega

theorem extreme (P : Nat → Prop) (u : Nat → Int) (e : i≤n) (p : P i) :
    ∃ j, j≤n ∧ P j ∧ ∀ k, k≤n → P k → u j≤u k := by
  induction n generalizing i with
  | zero => exact ⟨i,e,p,fun k l _ => by rw [show k=i by omega];omega⟩
  | succ n ih =>
    by_cases b : ∃ k, k≤n ∧ P k
    · obtain ⟨k,l,r⟩ := b
      obtain ⟨j,m,v,w⟩ := ih l r
      by_cases z : P (n+1) ∧ u (n+1)<u j
      · refine ⟨n+1,by omega,z.1,?_⟩
        intro k l h
        by_cases x : k=n+1
        · rw [x];omega
        have := w k (by omega) h;omega
      refine ⟨j,by omega,v,?_⟩
      intro k l h
      by_cases x : k=n+1
      · subst k;exact Int.le_of_not_gt (fun q => z ⟨h,q⟩)
      exact w k (by omega) h
    exact ⟨i,e,p,fun k l r => by
      have a : i=n+1 := by apply Classical.byContradiction;intro u;exact b ⟨i,by omega,p⟩
      have c : k=n+1 := by apply Classical.byContradiction;intro u;exact b ⟨k,by omega,r⟩
      rw [a,c];omega⟩

#print axioms floor49
end RegisterLimit.Readout.Cut
