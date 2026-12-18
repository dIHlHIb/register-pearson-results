import SharpPrice
namespace RegisterLimit.Readout
open RegisterLimit.Weighted
variable {s t u v : List Row} {f g : Row} {x y a d z : Int} {b c : Bool}
variable {n m k : Nat}


namespace Exact
variable {i j : Nat} {M : Int}

variable {mode : Nat}

structure Quiet (mode : Nat) (f : Row) (M : Int) : Prop where
  kind : mode=1 ∨ mode=2
  cost : ∀ i j, i≤255 → j≤255 → f.bit i≠f.bit j → pay mode ((i:Int)-j) (f.m i-f.m j)≤51-M

theorem Quiet.ends (q : Quiet mode f M) (p : LocalWidth f M) (a : Active f) (l : M≤3) :
    f.bit 255≠f.bit 0 ∧ 4≤f.m 255-f.m 0 ∧ (mode=2 → 2≤M → 5≤f.m 255-f.m 0) := by
  have := p 0 0 (by decide) (by decide) rfl
  have e : f.bit 255≠f.bit 0 := by
    intro y
    obtain ⟨i,v,m⟩ := a
    have := p 255 0 (by decide) (by decide) y
    have k := q.cost 255 i (by decide) v (by rw [y];exact Ne.symm m)
    have w := q.cost i 0 v (by decide) m
    rcases q.kind with rfl|rfl <;> simp [pay,penalty] at k w <;> omega
  have k := q.cost 255 0 (by decide) (by decide) e
  refine ⟨e,?_⟩
  rcases q.kind with rfl|rfl <;> simp only [pay,penalty] at k <;> simp only [if_true,if_false,show (1:Nat)≠2 by decide,show (2:Nat)≠1 by decide] at k <;> omega

theorem Quiet.cross (q : Quiet mode f M) (p : LocalWidth f M) (l : j<255)
    (x : f.bit (j+1)≠f.bit j) :
    -1≤f.m (j+1)-f.m j ∧ f.m (j+1)-f.m j≤1 ∧
      (2≤M → (mode=1 ∨ M=3) → f.m (j+1)=f.m j) := by
  have := p 0 0 (by decide) (by decide) rfl
  have a := q.cost _ _ (by omega) (by omega) x
  have b := q.cost _ _ (by omega) (by omega) (Ne.symm x)
  rcases q.kind with rfl|rfl <;> simp [pay,penalty] at a b <;> omega

theorem Quiet.span (q : Quiet mode f M) (p : LocalWidth f M)
    (e : f.bit 255≠f.bit 0) (w : 4≤f.m 255-f.m 0) :
    2≤M ∧ f.m 255-f.m 0≤2*M+1 ∧ ((mode=1 ∨ M=3) → f.m 255-f.m 0≤2*M) := by
  have next : ∃ j, j<255 ∧ f.bit (j+1)≠f.bit j := by
    apply Classical.byContradiction
    intro no
    have same (j) (hj : j≤255) : f.bit j=f.bit 0 := by
      induction j with
      | zero => rfl
      | succ j ih =>
        have a : f.bit (j+1)=f.bit j :=
          Classical.byContradiction (fun v => no ⟨j,by omega,v⟩)
        exact a.trans (ih (by omega))
    exact e (same 255 (by decide))
  obtain ⟨j,l,b⟩ := next
  have k := q.cross p l b
  have alt : (f.bit 255=f.bit (j+1) ∧ f.bit j=f.bit 0) ∨
             (f.bit 255=f.bit j ∧ f.bit (j+1)=f.bit 0) := by
    revert e b
    cases f.bit 255 <;> cases f.bit 0 <;> cases f.bit (j+1) <;> cases f.bit j <;> decide
  rcases alt with ⟨o,t⟩|⟨o,t⟩
  · have := p _ _ (by decide) (by omega) o
    have := p _ _ (by omega) (by decide) t
    omega
  have := p _ _ (by decide) (by omega) o
  have := p _ _ (by omega) (by decide) t
  omega

theorem riseAt (m : Nat → Int) (h : m 0<x) (u : x≤m 255) :
    ∃ i, i<255 ∧ m i<x ∧ x≤m (i+1) := by
  obtain ⟨k,a,p⟩ := RegisterLower.least (fun j => x≤m j) 255 u
  have l := p 255 u
  cases k with
  | zero => omega
  | succ k =>
    exact ⟨k,by omega,Int.lt_of_not_ge (fun b => by have := p k b;omega),a⟩


theorem noQuiet (q : Quiet mode f M) (p : LocalWidth f M) (a : Active f) (l : M≤3) : False := by
  obtain ⟨e,v,v'⟩ := q.ends p a l
  obtain ⟨m,w,w'⟩ := q.span p e v
  let A := if mode=2 ∧ M=2 then f.m 0+1 else f.m 255-M
  let B := if mode=2 ∧ M=2 then f.m 0+4 else f.m 0+M+1
  have U : f.m 0<A ∧ A≤f.m 255-M ∧ f.m 0+M<B ∧ B≤f.m 255 := by
    unfold A B;split <;> omega
  obtain ⟨i,u,r,b⟩ := riseAt f.m (x:=A) (by omega) (by omega)
  obtain ⟨j,h,c,d⟩ := riseAt f.m (x:=B) (by omega) (by omega)
  have ia : f.bit i=f.bit 0 := by
    apply Classical.byContradiction;intro n
    have y : f.bit 255=f.bit i := by
      revert e n;cases f.bit 255 <;> cases f.bit 0 <;> cases f.bit i <;> decide
    have := p 255 i (by decide) (by omega) y;omega
  have jb : f.bit (j+1)=f.bit 255 := by
    apply Classical.byContradiction;intro n
    have y : f.bit (j+1)=f.bit 0 := by
      revert e n;cases f.bit 255 <;> cases f.bit 0 <;> cases f.bit (j+1) <;> decide
    have := p (j+1) 0 (by omega) (by decide) y;omega
  have ib : f.bit (i+1)=f.bit 0 := by
    apply Classical.byContradiction;intro n
    have y : f.bit 255=f.bit (i+1) := by
      revert e n;cases f.bit 255 <;> cases f.bit 0 <;> cases f.bit (i+1) <;> decide
    have := p _ _ (by decide) (by omega) y
    have z := q.cross p u (by rw [ia];exact n)
    have := q.kind
    unfold A at r b;split at r <;> omega
  have ja : f.bit j=f.bit 255 := by
    apply Classical.byContradiction;intro n
    have y : f.bit j=f.bit 0 := by
      revert e n;cases f.bit 255 <;> cases f.bit 0 <;> cases f.bit j <;> decide
    have := p _ _ (by omega) (by decide) y
    have z := q.cross p h (by rw [jb];exact Ne.symm n)
    have := q.kind
    unfold B at c d;split at c <;> rename_i r1 <;> simp [r1] at d <;> omega
  have X := q.cost i (j+1) (by omega) (by omega) (by rw [ia,jb];exact Ne.symm e)
  have Y := q.cost j (i+1) (by omega) (by omega) (by rw [ja,ib];exact e)
  rcases q.kind with t|t
  · simp [t,pay,penalty] at X Y
    simp [A,B,t] at r b c d;omega
  simp [t,pay,penalty] at X Y
  by_cases z : M=2
  · simp [A,B,t,z] at r b c d;omega
  omega
end Exact

#print axioms Exact.noQuiet
end RegisterLimit.Readout
