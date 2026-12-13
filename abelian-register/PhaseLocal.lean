import PhaseTable

namespace Slope
open UniqueSum UniqueSum.Group
variable {N r M L : Nat} {G : Type} [Group G] {d : G}

def TightPaths (r L : Nat) (d : G) (l : List (RowN N G)) :=
  ∀ k u v, k≤L → Raw l (mul (-d) k) u v → u+(r+1)*k≤v+r*l.length

/-- Pad a proposed local displacement by a path through the other
    exceptional inputs. No step can have excess over the grid's error. -/
theorem localBound {a : RowN N G} {l : List (RowN N G)}
    (wide : r+1≤N) (gen : ∀ x : G, ∃ j, j<M ∧ x=mul d j)
    (dense : M+2*(l.length+1)≤2*L ∨ (M≤2*L ∧ 4*(l.length+1)≤M))
    (space : 2*(l.length+1)≤L)
    (tight : TightPaths r L d (a::l))
    {x y m : Nat} (hx : x≤N) (hy : y≤N) (dist : y≤x+(r+1)) (low : 2*m≤M)
    (move : a.f x=mul (-d) m+a.f y) : x+(r+1)*m≤y+r := by
  have one := Raw.cons hx hy move (rawStay l)
  simp only [RegisterLower.rightZero,Nat.add_zero] at one
  have first := tight m x y (by omega) one
  simp only [List.length_cons,Nat.mul_succ] at first
  have ms : m≤l.length+1 := by
    apply Nat.le_of_not_gt
    intro big
    have := Nat.mul_le_mul_left (r+1) (show l.length+1+1≤m by omega)
    rw [Nat.mul_succ,Nat.mul_succ,Nat.succ_mul] at this
    omega
  obtain ⟨j,u,v,path,limit,gain,loss,extra⟩ := badBuild (by omega : r≤N) (shortWay gen) l
  have zero := Raw.cons (a:=a) (x:=0) (y:=0) (d:=0) (Nat.zero_le N) (Nat.zero_le N)
    (zero_add _).symm path
  simp only [zero_add,Nat.zero_add] at zero
  have lim := tight j u v (by omega) zero
  simp only [List.length_cons,Nat.mul_succ] at lim
  have js : j≤l.length := by
    apply Nat.le_of_not_gt
    intro big
    have := Nat.mul_le_mul_left (r+1) (show l.length+1≤j by omega)
    rw [Nat.mul_succ,Nat.succ_mul] at this
    omega
  have both := Raw.cons hx hy move path
  rw [←mul_add] at both
  have cost := tight (m+j) _ _ (by omega) both
  rw [List.length_cons,Nat.mul_succ,Nat.mul_add] at cost
  omega

theorem phaseHead {a : RowN N G} {l : List (RowN N G)}
    (wide : r+1≤N) (gen : ∀ x : G, ∃ j, j<M ∧ x=mul d j)
    (dense : M+2*(l.length+1)≤2*L ∨ (M≤2*L ∧ 4*(l.length+1)≤M))
    (space : 2*(l.length+1)≤L)
    (tight : TightPaths r L d (a::l)) (two : d+d≠0) :
    Phase N r d a.f := by
  have check (i j : Nat) (ij : i≤j) (top : j≤N) (dist : j≤i+(r+1)) :
      (a.f j=a.f i ∧ j≤i+r) ∨ a.f j=d+a.f i := by
    by_cases eq : a.f j=a.f i
    · have stay : a.f j=mul (-d) 0+a.f i := eq.trans (zero_add _).symm
      have z := localBound wide gen dense space tight top (by omega) (by omega)
        (by omega : 2*0≤M) stay
      exact Or.inl ⟨eq,by omega⟩
    have nz : delta (a.f j) (a.f i) ≠ 0 := by
      intro e
      exact eq (((delta_eq _ _ _).mp e).trans (zero_add _))
    obtain ⟨m,pos,low,fwd|rev⟩ := shortWay gen _ nz
    · have shift := (delta_eq _ _ _).mp fwd
      have swap : a.f i=mul (-d) m+a.f j := by
        rw [shift,←add_assoc,add_comm (mul (-d) m),opposite,zero_add]
      have b := localBound wide gen dense space tight (by omega) top dist low swap
      have small : m=1 := by
        apply Nat.le_antisymm _ pos
        apply Nat.le_of_not_gt
        intro ne
        have := Nat.mul_le_mul_left (r+1) (show 2≤m by omega)
        rw [Nat.mul_two] at this
        omega
      right
      simpa only [small,mul,RegisterLower.rightZero] using shift
    · have b := localBound wide gen dense space tight top (by omega) (by omega)
        low ((delta_eq _ _ _).mp rev)
      have := Nat.le_mul_of_pos_right (r+1) pos
      omega
  refine phaseTable wide ?_ ?_ two
  · intro i j ij top dist
    exact (check i j ij top dist).imp_left And.left
  · intro i top
    rcases check i _ (by omega) top (Nat.le_refl _) with h|h
    · omega
    · exact h

#print axioms localBound
#print axioms phaseHead
end Slope
