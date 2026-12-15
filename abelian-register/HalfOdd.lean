import HalfPrice
namespace RegisterLimit.Readout
variable {s t : List Row} {f : Row} {x y z w K U : Int} {b c : Bool}
variable {V : Bool → Int} {D : Nat}

variable {v d e u M : Int}
variable {g : Row} {i j a k : Nat}

def LocalWidth (f : Row) (M : Int) :=
  ∀ i j, i≤255 → j≤255 → f.bit i=f.bit j → f.m i-f.m j≤M

def weak (f : Row) (M : Int) := ∀ i j : Nat, i≤255 → j≤255 → f.bit i≠f.bit j →
  (i:Int)-j-51*(f.m i-f.m j)≤51-M

theorem ends (p : LocalWidth f M) (a : Active f) (q : weak f M) (l : M≤3) :
    f.bit 255≠f.bit 0 ∧ M=3 ∧ 5≤f.m 255-f.m 0 := by
  obtain ⟨i,h,b⟩ := a
  have zero := p 0 0 (by decide) (by decide) rfl
  have flip : f.bit 255≠f.bit 0 := by
    intro e
    have := p 255 0 (by decide) (by decide) e
    have := q 255 i (by decide) h (by rw [e];exact Ne.symm b)
    have := q i 0 h (by decide) b
    omega
  have next : ∃ j, j<255 ∧ f.bit (j+1)≠f.bit j := by
    apply Classical.byContradiction
    intro no
    have same (j) (hj : j≤255) : f.bit j=f.bit 0 := by
      induction j with
      | zero => rfl
      | succ j ih =>
        have e : f.bit (j+1)=f.bit j :=
          Classical.byContradiction (fun v => no ⟨j,by omega,v⟩)
        exact e.trans (ih (by omega))
    exact flip (same 255 (by decide))
  obtain ⟨j,u,v⟩ := next
  have move := q j (j+1) (by omega) (by omega) (Ne.symm v)
  have rev := q (j+1) j (by omega) (by omega) v
  have cap := q 255 0 (by decide) (by decide) flip
  have alt : (f.bit 255=f.bit (j+1) ∧ f.bit j=f.bit 0) ∨
             (f.bit 255=f.bit j ∧ f.bit (j+1)=f.bit 0) := by
    clear move rev cap
    revert flip v
    cases f.bit 255 <;> cases f.bit 0 <;> cases f.bit (j+1) <;> cases f.bit j <;> decide
  rcases alt with ⟨o,t⟩|⟨o,t⟩
  · have := p _ _ (by decide) (by omega) o
    have := p _ _ (by omega) (by decide) t
    exact ⟨flip,by omega,by omega⟩
  have := p _ _ (by decide) (by omega) o
  have := p _ _ (by omega) (by decide) t
  exact ⟨flip,by omega,by omega⟩

theorem spread (f : Row) (a : Nat) :
    ∃ i j : Nat, a≤i ∧ i≤a+50 ∧ a≤j ∧ j≤a+50 ∧ 50≤(i:Int)-j-51*(f.m i-f.m j) := by
  by_cases h : ∃ i, a≤i ∧ i<a+50 ∧ f.m i<f.m (i+1)
  · obtain ⟨i,u,v,d⟩ := h
    exact ⟨i,i+1,by omega,by omega,by omega,by omega,by omega⟩
  have down (i : Nat) (hi : i≤50) : f.m (a+i)≤f.m a := by
    induction i with
    | zero => simp
    | succ i ih =>
      have := ih (by omega)
      have := Int.le_of_not_gt (fun l => h ⟨a+i,by omega,by omega,l⟩)
      rw [←Nat.add_assoc];omega
  have := down 50 (by decide)
  exact ⟨a+50,a,by omega,by omega,by omega,by omega,by omega⟩

theorem noWeak (p : LocalWidth f M) (a : Active f) (q : weak f M) (l : M≤3) : False := by
  obtain ⟨h,rfl,d⟩ := ends p a q l
  have left (i) (u : i≤50) : f.bit i=f.bit 0 := by
    by_cases e : f.bit i=f.bit 0
    · exact e
    have e' : f.bit 255=f.bit i := by
      revert h e
      cases f.bit 0 <;> cases f.bit 255 <;> cases f.bit i <;> decide
    have := p _ _ (by decide) (by omega) e'
    have := q 0 i (by decide) (by omega) (Ne.symm e);omega
  have right (i) (u : 205≤i) (v : i≤255) : f.bit i≠f.bit 0 := by
    intro e
    have := p _ _ v (by decide) e
    have := q i 255 v (by decide) (by rw [e];exact Ne.symm h);omega
  obtain ⟨i,j,_,v,_,w,m⟩ := spread f 0
  obtain ⟨k,r,o,t,y,z,n⟩ := spread f 205
  have := q i r (by omega) (by omega)
    (by rw [left i (by omega)];exact Ne.symm (right r y (by omega)))
  have := q k j (by omega) (by omega)
    (by rw [left j (by omega)];exact right k o (by omega))
  omega
#print axioms noWeak
end RegisterLimit.Readout
