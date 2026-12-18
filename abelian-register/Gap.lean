import ProfileCompact
namespace RegisterLimit.Readout.Cut
open RegisterLimit.Weighted RegisterLimit.Binary
variable {s t u v : List Row} {f g : Row} {x y a d z M w r : Int} {b c : Bool}
variable {n m k i j Q : Nat}

/-- A row admits n different messages at most. -/
def Few (f : Row) (n : Nat) :=
  ∃ l : Nat → Nat, (∀ i, i≤255 → l i<n) ∧
    ∀ i j, i≤255 → j≤255 → l i=l j → f.m i=f.m j ∧ f.bit i=f.bit j

theorem saturated {l : Nat → Nat} (h : ∀ i, i≤255 → l i<n)
    (m : Nat → Nat) (b : ∀ i, i<n → m i≤255)
    (p : ∀ i j, i<n → j<n → l (m i)=l (m j) → i=j) (u : i≤255) :
    ∃ j, j<n ∧ l i=l (m j) := by
  apply Classical.byContradiction;intro bad
  have v := lineCount (m:=n+1) (n:=n) (fun j => if j<n then l (m j) else l i)
    (by intro j _;dsimp only;split; exact h _ (b _ (by omega));exact h _ u)
    (by
      intro a c x y k
      dsimp only at k
      split at k <;> split at k
      · exact p _ _ (by omega) (by omega) k
      · exact (bad ⟨a,by omega,k.symm⟩).elim
      · exact (bad ⟨c,by omega,k⟩).elim
      omega)
  omega

/-- Within one color, close inputs permit only limited main displacement. -/
structure Close (f : Row) (m : Nat) : Prop where
  sep : ∀ i j, i≤255 → j≤255 → f.m i=f.m j → f.bit i=f.bit j → i<j+m
  near : ∀ i j, i≤255 → j≤255 → f.bit i=f.bit j → i≤j+1 → j≤i+1 → f.m i=f.m j
  step : ∀ i j, i≤255 → j≤255 → f.bit i=f.bit j → i≤j+m+1 → j≤i+m+1 → f.m i≤f.m j+1
  far : ∀ i j, i≤255 → j≤255 → f.bit i=f.bit j → f.m i≤f.m j+2 → i≤j+104+(m-1)

theorem noTight (h : Few f n) (c : Close f m) (a : 5≤n) (b : 38≤m)
    (p : ∀ i, i<n → i*m≤255) : False := by
  obtain ⟨l,H,G⟩ := h
  have inj (i j : Nat) (u : i<n) (v : j<n) (e : l (i*m)=l (j*m)) : i=j := by
    obtain ⟨q,r⟩ := G _ _ (p i u) (p j v) e
    have w := c.sep _ _ (p i u) (p j v) q r
    have z := c.sep _ _ (p j v) (p i u) q.symm r.symm
    have k (x y : Nat) (g : x<y) : x*m+m≤y*m := by
      simpa [Nat.add_mul] using Nat.mul_le_mul_right m (show x+1≤y by omega)
    exact Nat.le_antisymm (Nat.le_of_not_gt fun r => by have := k _ _ r;omega)
      (Nat.le_of_not_gt fun r => by have := k _ _ r;omega)
  have W (i : Nat) (u : i≤255) : ∃ j, j<n ∧ f.m i=f.m (j*m) ∧ f.bit i=f.bit (j*m) ∧
      i<j*m+m ∧ j*m<i+m := by
    obtain ⟨j,v,e⟩ := saturated H _ p inj u
    obtain ⟨q,r⟩ := G _ _ u (p j v) e
    exact ⟨j,v,q,r,c.sep _ _ u (p j v) q r,c.sep _ _ (p j v) u q.symm r.symm⟩
  have B (x : Nat) (u : x+1<n) : f.bit (x*m)≠f.bit ((x+1)*m) := by
    intro e
    have v := p (x+1) u
    have r (y : Nat) (j : x*m≤y) (k : y≤(x+1)*m) : f.bit y=f.bit (x*m) := by
      obtain ⟨z,_,_,w,l,t⟩ := W y (by omega)
      have l1 : x≤z := Nat.le_of_not_gt fun q => by
        have := Nat.mul_le_mul_right m (show z+1≤x by omega)
        rw [Nat.add_mul,Nat.one_mul] at this;omega
      have l2 : z≤x+1 := Nat.le_of_not_gt fun q => by
        have := Nat.mul_le_mul_right m (show x+1+1≤z by omega)
        rw [Nat.add_mul (x+1),Nat.one_mul] at this;omega
      rcases (show z=x ∨ z=x+1 by omega) with rfl|rfl
      · exact w
      exact w.trans e.symm
    have eq (y : Nat) (j : x*m≤y) (k : y≤(x+1)*m) : f.m y=f.m (x*m) := by
      induction y with
      | zero => rw [show x*m=0 by omega]
      | succ y ih =>
        by_cases o : y+1=x*m
        · rw [o]
        exact (c.near (y+1) y (by omega) (by omega) ((r _ j k).trans
          (r _ (by omega) (by omega)).symm) (by omega) (by omega)).trans (ih (by omega) (by omega))
    have w := c.sep _ _ v (p x (by omega)) (eq _ (Nat.mul_le_mul_right m (by omega)) (by omega)) e.symm
    rw [Nat.add_mul,Nat.one_mul] at w;omega
  have T (x : Nat) (u : x+2<n) :
      f.bit ((x+2)*m)=f.bit (x*m) ∧ f.m ((x+2)*m)≤f.m (x*m)+1 := by
    have d := B x (by omega)
    have e : f.bit ((x+2)*m)=f.bit (x*m) := two d.symm (Ne.symm (B (x+1) u))
    refine ⟨e,?_⟩
    have v := p (x+2) u
    have w := p x (by omega)
    have F (y : Nat) (j : x*m≤y) (k : y≤(x+2)*m) (r : f.bit y=f.bit (x*m)) :
        f.m y=f.m (x*m) ∨ f.m y=f.m ((x+2)*m) := by
      obtain ⟨z,_,g,h,l,t⟩ := W y (by omega)
      have l1 : x≤z := Nat.le_of_not_gt fun q => by
        have := Nat.mul_le_mul_right m (show z+1≤x by omega)
        rw [Nat.add_mul,Nat.one_mul] at this;omega
      have l2 : z≤x+2 := Nat.le_of_not_gt fun q => by
        have := Nat.mul_le_mul_right m (show x+2+1≤z by omega)
        rw [Nat.add_mul (x+2),Nat.one_mul] at this;omega
      rcases (show z=x ∨ z=x+1 ∨ z=x+2 by omega) with rfl|rfl|rfl
      · exact .inl g
      · exact (d (r.symm.trans h)).elim
      exact .inr g
    let P (y : Nat) := x*m≤y ∧ f.bit y=f.bit (x*m) ∧ f.m y=f.m (x*m)
    obtain ⟨y,l,⟨j,r,g⟩,last⟩ := extreme P (fun y => -(y:Int))
      (show x*m≤(x+2)*m by exact Nat.mul_le_mul_right m (by omega)) ⟨by omega,rfl,rfl⟩
    by_cases k : (x+2)*m≤y+m+1
    · have := c.step _ _ v (by omega) (e.trans r.symm) k (by omega);omega
    have N (z : Nat) (L : y<z) (U : z≤y+m+1) :
        f.bit z=f.bit ((x+1)*m) ∨ f.m ((x+2)*m)≤f.m (x*m)+1 := by
      by_cases q : f.bit z=f.bit ((x+1)*m)
      · exact .inl q
      have R := two d.symm q
      rcases F z (by omega) (by omega) R with Q|Q
      · have := last z (by omega) ⟨by omega,R,Q⟩;omega
      have := c.step z y (by omega) (by omega) (R.trans r.symm) (by omega) (by omega)
      exact .inr (by omega)
    apply Classical.byContradiction;intro no
    have eq (z : Nat) (L : y<z) (U : z≤y+m+1) : f.m z=f.m (y+1) := by
      induction z with
      | zero => omega
      | succ z ih =>
        by_cases h : z=y
        · rw [h]
        exact (c.near _ _ (by omega) (by omega) (((N _ L U).resolve_right no).trans
          ((N z (by omega) (by omega)).resolve_right no).symm) (by omega) (by omega)).trans
          (ih (by omega) (by omega))
    have := c.sep _ _ (by omega) (by omega) (eq (y+m+1) (by omega) (by omega))
      (((N _ (by omega) (by omega)).resolve_right no).trans
       ((N _ (by omega) (by omega)).resolve_right no).symm)
    omega
  obtain ⟨e,q⟩ := T 0 (by omega)
  obtain ⟨g,r⟩ := T 2 (by omega)
  have := c.far _ _ (p 4 (by omega)) (p 0 (by omega)) (g.trans e) (Int.le_trans r (by change f.m (2*m)≤f.m (0*m)+1 at q;omega))
  omega

#print axioms noTight
end RegisterLimit.Readout.Cut
