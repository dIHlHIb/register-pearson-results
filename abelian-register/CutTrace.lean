import CutFold
namespace RegisterLimit.Readout.Cut
open RegisterLimit.Weighted RegisterLimit.Binary
variable {s t u v : List Row} {f g : Row} {x y a d z M w r : Int} {b c : Bool}
variable {n m k i j Q : Nat}

open Classical
noncomputable def origin (f : Row) (b : Bool) :=
  if e : ∃ i, i≤255 ∧ f.bit i=b then e.choose else 0

theorem base (f : Row) (h : i≤255) :
    origin f (f.bit i)≤255 ∧ f.bit (origin f (f.bit i))=f.bit i := by
  have e : ∃ j, j≤255 ∧ f.bit j=f.bit i := ⟨i,h,rfl⟩
  unfold origin;rw [dif_pos e];exact e.choose_spec

noncomputable def start (s : List Row) (f : Row) (i : Nat) :=
  if Peers s then 0 else origin f (f.bit i)

noncomputable def fold (M : Int) (s : List Row) (f : Row) : Row :=
  ⟨fun i => mid (M/2) (f.m i-f.m (start s f i)),f.bit⟩

theorem traceFold : Traces f (fold M s f) := by
  intro i j _ _ e v
  simp [fold,start,e,v]

theorem folded (p : Setup M s) (e : f∈s) (l : i≤255) :
    (fold M s f).m i%(M/2)=(f.m i-f.m (start s f i))%(M/2) ∧
    -((s.length:Int)+10)≤(fold M s f).m i ∧ (fold M s f).m i≤(s.length:Int)+10 := by
  apply midEq _ (by have := p.big;omega)
  unfold start;split
  · exact oddSmall p e (by assumption) l (by decide)
  exact evenSmall p e l (base f l).1 (base f l).2.symm

theorem sameStart (w : (f::t).Perm s) (a : i≤255) (u : j≤255)
    (q : Delta t y z (xor (f.bit i) (f.bit j))) : start s f i=start s f j := by
  unfold start
  split
  · rfl
  rename_i h
  by_cases l : f.bit i=f.bit j
  · rw [l]
  exfalso;apply h
  intro g v m k
  have r : ∃ e, Within [f,e] s ∧ Active e ∧ Active f := by
    by_cases o : ∃ e∈t, Active e
    · obtain ⟨e,b,c⟩ := o
      refine ⟨e,((Within.pick b).cons f).trans ⟨[],by simpa using w⟩,c,?_⟩
      by_cases d : f.bit i=f.bit 0
      · exact ⟨j,u,by intro e;exact l (d.trans e.symm)⟩
      exact ⟨i,a,d⟩
    obtain ⟨_,_,_,_,_,_,p,r,_,_,b⟩ := q
    rw [p.fixed r (fun g m v => o ⟨g,m,v⟩),Bool.xor_self] at b
    exfalso;revert l b;cases f.bit i <;> cases f.bit j <;> decide
  obtain ⟨e,p,d,z⟩ := r
  have W : Within [f,e] (g::v) := p.trans ⟨[],by simpa using m.symm⟩
  obtain ⟨l,a,b,c⟩ := W.dropHead
  cases l with
  | nil => simp at c
  | cons r l =>
    have z1 := b.sub (show r∈r::l by simp)
    refine ⟨r,a.sub (by simp),?_⟩
    simp at z1
    rcases z1 with rfl|rfl <;> assumption

#print axioms sameStart
end RegisterLimit.Readout.Cut
