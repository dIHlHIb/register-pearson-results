import CutResidual
namespace RegisterLimit.Readout.Cut
open RegisterLimit.Weighted RegisterLimit.Binary
variable {s t u v : List Row} {f g : Row} {x y a d z M w r : Int} {b c : Bool}
variable {n m k i j Q : Nat}

theorem chooseSmall (h : Linear s) : ∃ f t, (f::t).Perm s ∧ Small f := by
  by_cases a : ∃ f∈s,Small f
  · obtain ⟨f,m,l⟩ := a
    obtain ⟨t,p⟩ := Within.pick m
    exact ⟨f,t,p,l⟩
  have g : ∃ x d, Delta s x d false ∧ 4*(s.length:Int)≤d := by
    clear h
    induction s with
    | nil => exact ⟨_,_,.nil,by simp⟩
    | cons f t ih =>
      obtain ⟨_,_,p,l⟩ := ih (fun ⟨f,m,u⟩ => a ⟨f,by simp [m],u⟩)
      have w : ∃ i j, i≤255 ∧ j≤255 ∧ f.bit i=f.bit j ∧ 4≤f.m i-f.m j := by
        apply Classical.byContradiction;intro k
        apply a
        exact ⟨f,by simp,fun i j v w r => Int.le_of_not_gt (fun z => k ⟨i,j,v,w,r,by omega⟩)⟩
      obtain ⟨_,_,i,j,r,v⟩ := w
      have B := (Delta.one f i j).add p
      rw [r,Bool.xor_self,Bool.xor_false] at B
      exact ⟨_,_,B,by rw [List.length_cons];omega⟩
  obtain ⟨_,_,p,l⟩ := g
  have := (h p).1;omega

theorem firstCap (h : Linear (f::s)) (a : Small f) : ¬Pay f false 50 := by
  intro y
  obtain ⟨b,q⟩ := earnAll s
  have v : Pay f b 50 := by cases b;exact y;exact cross50 a (hasActive h a)
  have W := v.earn.add q
  rw [Bool.xor_self] at W
  have := W.bound h (by decide)
  simp only [List.length_append,List.length_cons,List.length_nil] at this
  omega

theorem ordinary (h : Linear (f::g::s)) (a : Small f) :
    ∀ i j, i≤255 → j≤255 → R g i-R g j≤51 := by
  intro i j l u
  apply Int.le_of_not_gt
  intro no
  have p : Pay g (xor (g.bit i) (g.bit j)) 52 := ⟨i,j,l,u,rfl,by omega⟩
  obtain ⟨b,q⟩ := earnAll s
  have W := p.earn.add q
  have v (c : Bool) : Pay f c 49 := by
    cases c
    · exact floor49 a
    obtain ⟨i,j,m,n,e,y⟩ := cross50 a (hasActive h a)
    exact ⟨i,j,m,n,e,by omega⟩
  have T := (v (xor (xor (g.bit i) (g.bit j)) b)).earn.add W
  rw [Bool.xor_self] at T
  have := T.bound h (by decide)
  simp only [List.length_append,List.length_cons,List.length_nil] at this;omega

#print axioms ordinary
end RegisterLimit.Readout.Cut
