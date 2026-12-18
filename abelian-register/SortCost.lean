import Issue
namespace RegisterLimit.Readout.Cut
open RegisterLimit.Weighted RegisterLimit.Binary
variable {s t u v : List Row} {f g : Row} {x y a d z M w r : Int} {b c : Bool}
variable {n m k i j Q : Nat}

def Sorted (s : List Row) :=
  ∃ (f : Row) (t u : List Row), (f::(t++u)).Perm s ∧ t.length≤4 ∧
    (∀ g∈u,Few g 5) ∧
    ((Few f 6 ∧ Offer t 0 false (51*(t.length:Int))) ∨
     (Few f 6 ∧ Offer t 0 false (51*(t.length:Int)+3)) ∨
     (Few f 7 ∧ Offer t 0 false (51*(t.length:Int)+12)))

theorem Sorted.no (h : Sorted s) (big : 64≤Q) (l : Large s (2*Q+34) Sized) (p : Sharp (16*(Q:Int)) s) : False := by
  obtain ⟨f,t,u,r,k,a,b⟩ := h
  have v : Sharp (16*(Q:Int)) (f::(t++u)) := p.perm r
  have L : Large u (2*Q+29) Sized := l.after (t:=f::t) r (by rw [List.length_cons];omega)
  obtain ⟨X,Y⟩ := reserve (Q:=Q) a L
  rcases b with ⟨m,w⟩|⟨m,w⟩|⟨m,w⟩
  · rcases Y with Y|Y
    · obtain ⟨b,q⟩ := Y.bill (H:=49) v w (by omega)
      exact unitBlock (m:=50) m (by decide) (by decide) (by intro;omega) (.inr ⟨rfl,by decide⟩) big q
    obtain ⟨b,q⟩ := Y.bill (H:=49) v w (by omega)
    exact doubleBlock m big q
  · obtain ⟨b,q⟩ := X.bill (H:=46) v w (by omega)
    exact unitBlock (m:=47) m (by decide) (by decide) (by intro;omega) (.inl ⟨rfl,by decide⟩) big q
  obtain ⟨b,q⟩ := X.bill (H:=37) v w (by omega)
  exact unitBlock (m:=38) m (by decide) (by decide) (by intro;omega) (.inl ⟨rfl,by decide⟩) big q

theorem baseline {y : Int} (h : ∀ f∈s,Few f n) (k : y+10*n≤101+(RegisterLimit.Binary.fee n:Int)) :
    Offer s 0 false (y*(s.length:Int)) := by
  induction s with
  | nil => exact ⟨_,.nil,by simp⟩
  | cons f s ih =>
    have A := (h f (List.mem_cons_self ..)).free k
    have B := ih (fun f p => h _ (List.mem_cons_of_mem _ p))
    apply (A.add B).down;rw [List.length_cons,Int.natCast_add,Int.mul_add];simp;omega

#print axioms Sorted.no
end RegisterLimit.Readout.Cut
