import Plateau

/-! A path through the exceptional rows, charging an oriented adjacent
step only while the accumulated coefficient is below the next row count. -/
namespace Slope
open UniqueSum UniqueSum.Group
variable {N r M : Nat} {G : Type} [Group G] {d : G}

private theorem opposite (d : G) (i : Nat) : mul (-d) i+mul d i=0 := by
  induction i with
  | zero => exact zero_add _
  | succ i ih =>
    change (-d+mul (-d) i)+(d+mul d i)=0
    rw [add_assoc,←add_assoc (mul (-d) i),add_comm (mul (-d) i) d,
      add_assoc d,ih,RegisterLower.rightZero,neg_add]

private theorem neighbor (a : RowN N G) (ne : a.f N≠a.f 0) :
    ∃ i, i<N ∧ a.f (i+1)≠a.f i := by
  apply Classical.byContradiction
  intro none
  have allEq (i : Nat) (hi : i≤N) : a.f i=a.f 0 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have step : a.f (i+1)=a.f i :=
        Classical.byContradiction (fun h => none ⟨i,by omega,h⟩)
      exact step.trans (ih (by omega))
  exact ne (allEq N (Nat.le_refl _))

private theorem oriented (short : ∀ x : G, x≠0 → ∃ j,
      1≤j ∧ 2*j≤M ∧ (x=mul d j ∨ x=mul (-d) j))
    (a : RowN N G) (ne : a.f N≠a.f 0) :
    ∃ m x y, 1≤m ∧ 2*m≤M ∧ x≤N ∧ y≤N ∧ y≤x+1 ∧ a.f x=mul (-d) m+a.f y := by
  obtain ⟨i,hi,changed⟩ := neighbor a ne
  let z := delta (a.f (i+1)) (a.f i)
  have nz : z≠0 := by
    intro eq
    exact changed (by simpa only [zero_add] using (delta_eq _ _ _).mp eq)
  obtain ⟨m,pos,low,direct|back⟩ := short z nz
  · have forward := (delta_eq _ _ _).mp direct
    refine ⟨m,i,i+1,pos,low,by omega,by omega,by omega,?_⟩
    rw [forward,←add_assoc,opposite,zero_add]
  · exact ⟨m,i+1,i,pos,low,by omega,by omega,by omega,(delta_eq _ _ _).mp back⟩

theorem rawStay (l : List (RowN N G)) : Raw l 0 0 0 := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    simpa only [zero_add,Nat.zero_add] using
      Raw.cons (a:=a) (x:=0) (y:=0) (d:=0) (Nat.zero_le _) (Nat.zero_le _)
        (zero_add _).symm ih

theorem badBuild (hr : r≤N)
    (short : ∀ x : G, x≠0 → ∃ j, 1≤j ∧ 2*j≤M ∧ (x=mul d j ∨ x=mul (-d) j))
    (l : List (RowN N G)) :
    ∃ j u v, Raw l (mul (-d) j) u v ∧ 2*j≤M+2*l.length ∧
      v+r*l.length≤u+(r+1)*j ∧ v≤u+l.length ∧ (4*l.length≤M → 2*j≤M) := by
  induction l with
  | nil => exact ⟨0,0,0,.nil,by simp,by simp,by simp,by simp⟩
  | cons a l ih =>
    obtain ⟨j,u,v,path,cost,gain,dist,budget⟩ := ih
    have keep (h : 4*(a::l).length≤M) : 2*j≤M := by
      simp only [List.length_cons] at h
      exact budget (by omega)
    by_cases enough : l.length+1≤j
    · have next := Raw.cons (a:=a) (x:=0) (y:=0) (d:=0) (Nat.zero_le _) (Nat.zero_le _)
          (zero_add _).symm path
      simp only [zero_add,Nat.zero_add] at next
      refine ⟨j,u,v,next,by simp; omega,?_,by simp; omega,keep⟩
      have paid := Nat.mul_le_mul_left (r+1) enough
      simp only [List.length_cons,Nat.mul_succ,Nat.succ_mul] at paid ⊢
      omega
    · by_cases flat : a.f N=a.f 0
      · have next := Raw.cons (a:=a) (x:=N) (y:=0) (d:=0) (Nat.le_refl _) (Nat.zero_le _)
            (flat.trans (zero_add _).symm) path
        simp only [zero_add,Nat.zero_add] at next
        refine ⟨j,N+u,v,next,by simp; omega,?_,by simp; omega,keep⟩
        simp only [List.length_cons,Nat.mul_succ]
        omega
      · obtain ⟨m,x,y,pos,low,hx,hy,step,eq⟩ := oriented short a flat
        by_cases spans : l.length+1≤m
        · have alone := Raw.cons hx hy eq (rawStay l)
          simp only [RegisterLower.rightZero,Nat.add_zero] at alone
          refine ⟨m,x,y,alone,by omega,?_,by simp; omega,fun _ => low⟩
          have paid := Nat.mul_le_mul_left (r+1) spans
          simp only [List.length_cons,Nat.mul_succ,Nat.succ_mul] at paid ⊢
          omega
        · have next := Raw.cons hx hy eq path
          rw [←mul_add] at next
          refine ⟨m+j,x+u,y+v,next,?_,?_,?_,?_⟩
          · simp only [List.length_cons]; omega
          · have paid := Nat.le_mul_of_pos_right (r+1) pos
            simp only [List.length_cons,Nat.mul_succ,Nat.mul_add]
            omega
          · simp only [List.length_cons]; omega
          · simp only [List.length_cons]; omega

theorem badPath {N r M : Nat} {G : Type} [Group G] {d : G} (hr : r≤N)
    (short : ∀ x : G, x≠0 → ∃ j, 1≤j ∧ 2*j≤M ∧ (x=mul d j ∨ x=mul (-d) j))
    (l : List (RowN N G)) :
    ∃ j u v, Raw l (mul (-d) j) u v ∧ 2*j≤M+2*l.length ∧
      v+r*l.length≤u+(r+1)*j := by
  obtain ⟨j,u,v,path,cost,gain,_⟩ := badBuild hr short l
  exact ⟨j,u,v,path,cost,gain⟩

#print axioms badPath

/-- A list of at most a quarter of the group order admits an exceptional-row
    path whose negative coefficient is already in the shorter half. -/
theorem badShort {N r M : Nat} {G : Type} [Group G] {d : G} (hr : r≤N)
    (short : ∀ x : G, x≠0 → ∃ j, 1≤j ∧ 2*j≤M ∧ (x=mul d j ∨ x=mul (-d) j))
    (l : List (RowN N G)) (size : 4*l.length≤M) :
    ∃ j u v, Raw l (mul (-d) j) u v ∧ 2*j≤M ∧ v+r*l.length≤u+(r+1)*j := by
  obtain ⟨j,u,v,path,_,gain,_,small⟩ := badBuild hr short l
  exact ⟨j,u,v,path,small size,gain⟩

#print axioms badShort
end Slope
