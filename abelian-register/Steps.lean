import PairCheck
namespace RegisterLimit.Readout.Cut
open RegisterLimit.Weighted RegisterLimit.Binary
variable {s t u v : List Row} {f g : Row} {x y a d z M w r : Int} {b c : Bool}
variable {n m k i j Q : Nat}

variable {L C : Int} {h w : Nat}

def Step (f : Row) := ∃ x b, Plays f x 52 52 b

def MatchStep (Q : Nat) (x : Int) (b : Bool) (f : Row) :=
  ∃ y, y%(16*(Q:Int))=x%(16*(Q:Int)) ∧ Plays f y 52 52 b

def ParityStep (d : Int) (f : Row) := ∃ x b, x%2=d ∧ Plays f x 52 52 b

abbrev OddStep := ParityStep 1

theorem twoFlags (h : Large v 3 (ParityStep d)) :
    ∃ f g x y b, Within [f,g] v ∧ x%2=d ∧ y%2=d ∧
      Plays f x 52 52 b ∧ Plays g y 52 52 b := by
  have p : Large v 3 (fun f => (∃ x, x%2=d ∧ Plays f x 52 52 false) ∨
      ∃ x, x%2=d ∧ Plays f x 52 52 true) := by
    apply h.reduce (by decide)
    rintro f ⟨x,b,u,r⟩
    cases b
    · exact .inl ⟨_,u,r⟩
    exact .inr ⟨_,u,r⟩
  obtain ⟨b,t,w,l,T⟩ : ∃ b, Large v 2 (fun f => ∃ x, x%2=d ∧ Plays f x 52 52 b) := by
    rcases p.splitTwo (k:=2) (m:=2) (by decide) with q|q
    · exact ⟨_,q⟩
    exact ⟨_,q⟩
  obtain ⟨f,j,rfl⟩ := List.exists_cons_of_ne_nil (show t≠[] by intro z;subst t;exact absurd l (by decide))
  obtain ⟨g,v,rfl⟩ := List.exists_cons_of_ne_nil (show j≠[] by intro z;subst j;simp at l)
  obtain ⟨x,o,F⟩ := T f (by simp)
  obtain ⟨y,r,G⟩ := T g (by simp)
  exact ⟨_,_,x,y,b,w.pair (by simp),o,r,F,G⟩

theorem oddSupply (e : LinkedSteps Q s) (h : Large s 15 Step) : Large s 13 OddStep := by
  have k : Large s 15 (fun f => (∃ x b, x%2=0 ∧ Plays f x 52 52 b) ∨ OddStep f) := by
    apply h.reduce (by decide)
    rintro f ⟨x,b,a⟩
    by_cases j : x%2=0
    · exact .inl ⟨_,_,j,a⟩
    exact .inr ⟨x,b,by omega,a⟩
  rcases k.splitTwo (k:=3) (m:=13) (by decide) with P|P
  · obtain ⟨f,u,x,y,b,w,o,r,F,G⟩ := twoFlags (d:=0) P
    have Z := (e _ _ w _ _ _ F G (by omega)).2
    have := congrDown Z (show (4:Int) ∣ 16*(Q:Int) from ⟨4*Q,by omega⟩)
    omega
  exact P

#print axioms oddSupply
end RegisterLimit.Readout.Cut
