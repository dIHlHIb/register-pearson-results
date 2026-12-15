import HalfShift
namespace RegisterLimit.Readout
variable {s t : List Row} {f : Row} {x y z w K U : Int} {b c : Bool}
variable {V : Bool → Int} {D : Nat}

variable {v d e u M : Int}
variable {g : Row} {i j a k : Nat}

def Inc (s t : List Row) := ∀ x z b, Run s x z b → Run t x z b
theorem Inc.add (m : Inc s t) (f : Row) : Inc (f::s) (f::t) := by
  intro x z b p
  cases p with
  | cons i h l => exact .cons i h (m _ _ _ l)

theorem Inc.move (m : Inc s t) (h : Move s v d) : Move t v d := by
  obtain ⟨x,y,z,w,b,k,l,r,a,q⟩ := h
  exact ⟨x,y,z,w,b,k,m _ _ _ l,m _ _ _ r,a,q⟩

theorem Inc.sub (m : Inc s t) (p : Safe t) : Safe s :=
  fun _ _ h => p _ _ (m.move h)

theorem Inc.done (m : Inc s t) (h : Checked s v d) : Checked t v d :=
  ⟨m.move h.1,h.2⟩

theorem Safe.beginList (p : Safe (s++t)) : Safe s := by
  intro v d m
  have q := m.plus (Move.nothing t)
  rw [Int.add_zero,Int.add_zero] at q;exact p _ _ q

theorem pull (F : Row → Row) (l : Run (s.map F) x z b) (r : Run (s.map F) y w c) (h : b≠c) :
    ∃ g t i j X Y Z W B, t.length+1=s.length ∧ Inc (g::t) s ∧
      i≤255 ∧ j≤255 ∧ (F g).bit i≠(F g).bit j ∧
      Run (t.map F) X Z B ∧ Run (t.map F) Y W B ∧
      x=i+X ∧ y=j+Y ∧ z=(F g).m i+Z ∧ w=(F g).m j+W := by
  induction s generalizing x y z w b c with
  | nil => cases l;cases r;contradiction
  | cons f s ih =>
    rw [List.map_cons] at l r
    cases l with
    | @cons _ _ x z b i hi l =>
      cases r with
      | @cons _ _ y w c j hj r =>
        by_cases e : (F f).bit i=(F f).bit j
        · rw [e] at h
          obtain ⟨g,t,a,k,X,Y,Z,W,B,n,m,u,v,o,L,R,j1,j2,j3,j4⟩ :=
            ih l r (fun a => h (by rw [a]))
          have L' := Run.cons (f:=F f) i hi L
          rw [e] at L'
          refine ⟨g,f::t,a,k,_,_,_,_,_,by simp [n],?_,u,v,o,L',.cons j hj R,
            by omega,by omega,by omega,by omega⟩
          exact fun _ _ _ p => m.add f _ _ _ p.swap
        have a : b=c := by
          revert e h
          cases (F f).bit i <;> cases (F f).bit j <;> cases b <;> cases c <;> decide
        subst c
        exact ⟨f,s,i,j,x,y,z,w,b,rfl,fun _ _ _ p => p,hi,hj,e,l,r,rfl,rfl,rfl,rfl⟩
#print axioms pull
end RegisterLimit.Readout
