import CutLocal
namespace RegisterLimit.Readout.Cut
open RegisterLimit.Weighted RegisterLimit.Binary
variable {s t u v : List Row} {f g : Row} {x y a d z M w r : Int} {b c : Bool}
variable {n m k i j Q : Nat}

theorem two {a b c : Bool} (e : a≠b) (n : c≠a) : c=b :=
  (show ∀ a b c : Bool, a≠b → c≠a → c=b by decide) _ _ _ e n

theorem cross50 (a : Small f) (ac : Active f) : Pay f true 50 := by
  apply Classical.byContradiction;intro h
  have E : f.bit 0≠f.bit 255 := by
    intro e
    obtain ⟨j,k,u⟩ := ac
    have := cross h k (by decide) u
    have := cross h k (by decide) (show f.bit j≠f.bit 255 by rw [←e];exact u)
    have := a 255 0 (by decide) (by decide) e.symm
    unfold R at *;omega
  obtain ⟨i,l,v,p⟩ := extreme (fun j => f.bit j=f.bit 255) (R f)
    (by decide : 255≤255) rfl
  obtain ⟨j,k,w,q⟩ := extreme (fun j => f.bit j=f.bit 0) (fun j => -R f j)
    (by decide : 0≤255) rfl
  have G := cross h (by decide : 0≤255) (by decide : 255≤255) E
  have s := p 255 (by decide) rfl
  have t := q 0 (by decide) rfl
  have U : R f 255-R f 0≤47 := by unfold R at *;omega
  have A : R f i - R f 0 ≤ 48 ∧ -49 ≤ R f i - R f 0 := by
    have := cross h l (by decide) (v ▸ Ne.symm E : f.bit i≠f.bit 0)
    omega
  have B : R f j - R f 255 ≤ 49 ∧ -48 ≤ R f j - R f 255 := by
    have := cross h k (by decide : 255≤255) (by rw [w];exact E)
    omega
  let m := (207+R f i-R f 0).toNat
  let n := (48+R f j-R f 255).toNat
  have L : m≤255 := by unfold m;omega
  have K : n≤255 := by unfold n;omega
  have C : f.bit m=f.bit 255 := by
    apply two E;intro e
    have := a _ _ L (by decide) e
    have := cross h L l (by rw [e,v];exact E)
    unfold m R at *;omega
  have D : f.bit n=f.bit 0 := by
    apply two (Ne.symm E);intro e
    have := a _ _ (by decide) K e.symm
    have := cross h K k (by rw [e,w];exact Ne.symm E)
    unfold n R at *;omega
  have H : 51≤R f m-R f i := by
    have := p m L C
    unfold m R at *;omega
  have J : 51≤R f j-R f n := by
    have := q n K D
    unfold n R at *;omega
  have := cross h L K (by rw [C,D];exact Ne.symm E)
  have := cross h k l (by rw [w,v];exact E)
  omega

theorem common51 (f : Row) : ∃ i j, i≤255 ∧ j≤255 ∧ j≤i+1 ∧ 51≤R f i-R f j := by
  apply Classical.byContradiction;intro h
  have e (i j : Nat) (l : i≤255) (k : j≤255) (a : j≤i+1) : R f i-R f j<51 :=
    Int.lt_of_not_ge (fun p => h ⟨_,_,l,k,a,p⟩)
  have g (i : Nat) (l : i≤51) : f.m i=f.m 0 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have := ih (by omega)
      have := e (i+1) i (by omega) (by omega) (by omega)
      have := e i (i+1) (by omega) (by omega) (by omega)
      unfold R at *;omega
  have := g 51 (by decide)
  have := e 51 0 (by omega) (by omega) (by omega)
  unfold R at *;omega

#print axioms cross50
end RegisterLimit.Readout.Cut
