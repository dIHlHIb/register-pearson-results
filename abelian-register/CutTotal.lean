import CutAlphabet
namespace RegisterLimit.Readout.Cut
open RegisterLimit.Weighted RegisterLimit.Binary
variable {s t u v : List Row} {f g : Row} {x y a d z M w r : Int} {b c : Bool}
variable {n m k i j Q : Nat}

def Required (s : List Row) :=
  (∀ f∈s, Need f 2) ∧ ∃ f∈s, Need f 1

theorem Required.perm (p : Required s) (m : s.Perm t) : Required t := by
  obtain ⟨h,f,e,w⟩ := p
  exact ⟨fun g r => h g (m.mem_iff.mpr r),f,m.mem_iff.mp e,w⟩

theorem Required.back {F : Row → Row} (p : Required (s.map F)) (q : ∀ f, Traces f (F f)) :
    Required s := by
  obtain ⟨u,g,m,w⟩ := p
  obtain ⟨f,r,rfl⟩ := List.mem_map.mp m
  exact ⟨fun f h => (u _ (List.mem_map_of_mem h)).back (q f),f,r,w.back (q f)⟩

def Grades (s : List Row) :=
  ∃ f t, (f::t).Perm s ∧ Small f ∧ (¬Pay f false 50) ∧ ∀ g∈t, Regular g

theorem Linear.grades (h : Linear s) : Grades s := by
  obtain ⟨f,t,u,k⟩ := chooseSmall h
  have v : Linear (f::t) := h.perm u
  refine ⟨f,t,u,k,firstCap v k,?_⟩
  intro g m
  obtain ⟨a,p⟩ := Within.pick m
  exact regularGrade (ordinary (v.perm (p.cons f)) k)

theorem Grades.required (h : Grades s) : Required s := by
  obtain ⟨f,t,p,q,k,l⟩ := h
  have a := specialNeed q k
  apply Required.perm _ p
  refine ⟨?_,f,by simp,a⟩
  intro g m
  rcases List.mem_cons.mp m with rfl|v
  · exact a.weaken
  exact (l _ v).need

theorem Bank.high (p : Bank s) : ∀ f∈s, Need f 2 := by
  have u {f : Row} {k : Card} (a : Shows f k) : Need f 2 := by
    obtain ⟨c,e,u⟩ := a.law
    apply Regular.need
    refine ⟨c,by omega,?_⟩
    intro i l
    rw [u _ l,u 0 (by decide)];omega
  induction p with
  | nil => simp
  | @cons f g t a _ ih =>
    obtain ⟨_,v,b⟩ := a
    intro w e
    simp only [List.mem_cons] at e
    rcases e with rfl|rfl|r
    · exact u v
    · exact u b
    exact ih _ r

#print axioms Linear.grades
end RegisterLimit.Readout.Cut
