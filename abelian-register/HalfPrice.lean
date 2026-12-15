import HalfLift
namespace RegisterLimit.Readout
variable {s t : List Row} {f : Row} {x y z w K U : Int} {b c : Bool}
variable {V : Bool → Int} {D : Nat}

variable {v d e u M : Int}
variable {g : Row} {i j a k : Nat}

def Cap (s : List Row) (M : Int) :=
  ∀ x y z w b c, Run s x z b → Run s y w c → z-w≤M

theorem maxWidth (s : List Row) : ∃ x y z w b c, Run s x z b ∧ Run s y w c ∧ Cap s (z-w) := by
  induction s with
  | nil =>
    refine ⟨_,_,_,_,_,_,.nil,.nil,?_⟩
    intro x y z w b c l r;cases l;cases r;omega
  | cons f s ih =>
    obtain ⟨x,y,z,w,b,c,l,r,m⟩ := ih
    obtain ⟨i,j,u,v,q⟩ := whole f.m
    refine ⟨_,_,_,_,_,_,.cons i u l,.cons j v r,?_⟩
    intro X Y Z W B C L R
    cases L with
    | cons a ha d =>
      cases R with
      | cons k hk e =>
        have := q a k ha hk
        have := m _ _ _ _ _ _ d e
        omega

def Fee (f : Row) (M R : Int) :=
  ∃ i j : Nat, i≤255 ∧ j≤255 ∧ 55≤R+M ∧ 251≤R+50*M ∧ R≤net ((i:Int)-j) (f.m i-f.m j)

theorem fee (p : Range f M) : ∃ R, Fee f M R := by
  by_cases l : M≤3
  · have := p 255 0 (by decide) (by decide)
    exact ⟨254-51*M,255,0,by decide,by decide,by omega,by omega,by unfold net;omega⟩
  by_cases e : M=4
  · by_cases a : ∃ i, i≤204 ∧ f.m (i+51)≤f.m i
    · obtain ⟨i,u,v⟩ := a
      exact ⟨51,i+51,i,by omega,by omega,by omega,by omega,by unfold net;omega⟩
    have step (i : Nat) (u : i≤204) : f.m i<f.m (i+51) :=
      Int.lt_of_not_ge (fun h => a ⟨i,u,h⟩)
    have j1 := step 0 (by decide)
    have j2 := step 51 (by decide)
    have j3 := step 102 (by decide)
    have j4 := step 153 (by decide)
    have j5 := step 204 (by decide)
    have := p 255 0 (by decide) (by decide)
    simp only [Nat.reduceAdd] at j1 j2 j3 j4 j5
    omega
  by_cases a : ∃ i, i<50 ∧ f.m i<f.m (i+1)
  · obtain ⟨i,u,v⟩ := a
    exact ⟨50,i,i+1,by omega,by omega,by omega,by omega,by unfold net;omega⟩
  have down (i : Nat) (h : i≤50) : f.m i≤f.m 0 := by
    induction i with
    | zero => omega
    | succ i ih =>
      have := ih (by omega)
      have := Int.le_of_not_gt (fun h => a ⟨i,by omega,h⟩)
      omega
  have := down 50 (by decide)
  exact ⟨50,50,0,by decide,by decide,by omega,by omega,by unfold net;omega⟩

theorem charges (p : Cap s M) :
    ∃ x y z w b c, Run s x z b ∧ Run s y w c ∧
      55*(s.length:Int)≤net (x-y) (z-w)+M ∧ 251*(s.length:Int)≤net (x-y) (z-w)+50*M := by
  induction s generalizing M with
  | nil =>
    have := p _ _ _ _ _ _ .nil .nil
    exact ⟨_,_,_,_,_,_,.nil,.nil,by simp [net];omega,by simp [net];omega⟩
  | cons f s ih =>
    obtain ⟨a,k,ha,hk,h⟩ := whole f.m
    have m : Cap s (M-(f.m a-f.m k)) := by
      intro x y z w b c l r
      have := p _ _ _ _ _ _ (.cons a ha l) (.cons k hk r);omega
    obtain ⟨x,y,z,w,b,c,l,r,o,t⟩ := ih m
    obtain ⟨R,i,j,hi,hj,u,v,d⟩ := fee (f:=f) h
    refine ⟨_,_,_,_,_,_,.cons i hi l,.cons j hj r,?_⟩
    have := netAdd ((i:Int)-j) (f.m i-f.m j) (x-y) (z-w)
    rw [List.length_cons,Int.natCast_add,Int.natCast_one,
      show (i:Int)+x-(j+y)=(i:Int)-j+(x-y) by omega,
      show f.m i+z-(f.m j+w)=f.m i-f.m j+(z-w) by omega];omega
#print axioms maxWidth
#print axioms charges
end RegisterLimit.Readout
