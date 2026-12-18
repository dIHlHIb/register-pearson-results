import CutTaps
namespace RegisterLimit.Readout.Cut
open RegisterLimit.Weighted RegisterLimit.Binary
variable {s t u v : List Row} {f g : Row} {x y a d z M w r : Int} {b c : Bool}
variable {n m k i j Q : Nat}

/-- Two witnesses per level. -/
def mark (i : Nat) := 48+52*(i/2)+2*(i%2)

def Need (f : Row) (n : Nat) :=
  Taps f n ∧
  (∀ i j, i≤255 → j≤255 → f.m i=f.m j → f.bit i=f.bit j → i≤j+51) ∧
  (n=1 → ∀ i j, i<8 → j<8 → f.m (mark i)=f.m (mark j) → f.bit (mark i)=f.bit (mark j) → i=j)

theorem markOk (h : i<8) : mark i≤255 := by unfold mark;omega

theorem Need.back (p : Need g n) (q : Traces f g) : Need f n := by
  refine ⟨p.1.back q,?_,?_⟩
  · intro i j l u a b
    obtain ⟨c,d⟩ := q _ _ l u a b
    exact p.2.1 _ _ l u c d
  intro v i j l u a b
  obtain ⟨c,d⟩ := q _ _ (markOk l) (markOk u) a b
  exact p.2.2 v _ _ l u c d

theorem Need.weaken (p : Need f 1) : Need f 2 :=
  ⟨p.1.weaken,p.2.1,fun z => by contradiction⟩

theorem Regular.need (p : Regular f) : Need f 2 := by
  refine ⟨p.taps,?_,fun z => by contradiction⟩
  intro i j l u e _
  obtain ⟨c,_,h⟩ := p
  have := h i l;have := h j u;omega

theorem specialMark (a : Small f) (p : ¬Pay f false 50) (h : i<8) :
    (f.bit (mark i)=f.bit 0 ↔ i%2=0) := by
  have l := markOk h
  have k := sameHead a p (i:=49) (by decide) (by decide)
  have b : f.bit 255≠f.bit 0 := by
    intro e
    have := a _ _ (by decide) (by decide) e
    have := same p (by decide) (by decide) e
    unfold R at *;omega
  have endFlag (x : Nat) (l : 206≤x) (u : x≤255) : f.bit x=f.bit 255 := by
    apply Classical.byContradiction;intro notLast
    have g := two b notLast
    have := a _ _ u (by decide) g
    have := same p u (by decide) g
    unfold R at *;omega
  have endLabel (i : Nat) (l : i≤49) : f.m (206+i)=f.m 206 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have := ih (by omega)
      have g := same p (i:=206+(i+1)) (j:=206+i) (by omega) (by omega)
        ((endFlag _ (by omega) (by omega)).trans (endFlag _ (by omega) (by omega)).symm)
      unfold R at g;omega
  have tailEq : f.m 255=f.m 206 := endLabel 49 (by decide)
  have z := endFlag 206 (by decide) (by decide)
  constructor
  · intro r
    have := same p l (by decide) r
    have := same p l (by decide) (r.trans k.1.symm)
    unfold R mark at *;omega
  intro r
  apply Classical.byContradiction;intro w
  have g : f.bit (mark i)=f.bit 255 := two b.symm w
  have e := same p (by decide) (by decide) z
  have := same p l (by decide) g
  have := same p l (by decide) (g.trans z.symm)
  unfold R mark at *;omega

theorem specialNeed (a : Small f) (p : ¬Pay f false 50) : Need f 1 := by
  have r (i j : Nat) (l : i≤255) (u : j≤255) (e : f.m i=f.m j) (k : f.bit i=f.bit j) :
      i≤j+49 := by have := same p l u k;unfold R at *;omega
  refine ⟨specialTaps a p,fun i j l u e k => by have := r i j l u e k;omega,?_⟩
  intro _ i j l u e v
  have U := r _ _ (markOk l) (markOk u) e v
  have V := r _ _ (markOk u) (markOk l) e.symm v.symm
  have q := specialMark a p l
  rw [v,specialMark a p u] at q
  unfold mark at *;omega

#print axioms specialNeed
end RegisterLimit.Readout.Cut
