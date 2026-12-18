import LocalWidth
namespace RegisterLimit.Readout
open RegisterLimit.Weighted
variable {s t u v : List Row} {f g : Row} {x y a d z : Int} {b c : Bool}
variable {n m k : Nat} {wide : Bool}


def Ordered (f : Row) := Thin f ∧ ArcBound 4 f ∧ center10 (widthEnd f)=4
def coord (f : Row) (i : Nat) := center10 (f.m i-f.m 0)

theorem ArcBound.symm {i j : Nat} (h : ArcBound 4 f) (l : i≤255) (m : j≤255) :
    -4≤center10 (f.m i-f.m j) ∧ center10 (f.m i-f.m j)≤4 := by
  have u := h _ _ l m
  have v := h _ _ m l
  have no : center10 (f.m i-f.m j)≠ -512 := by
    intro p
    unfold center10 at *
    omega
  unfold center10 at *;omega

theorem Aligned.oriented (h : Aligned s wide) (v : Large s 230 (ArcBound 4)) :
    Large s 190 Ordered := by
  obtain ⟨t,w,l,q⟩ := v
  have b := h.toBetter.limit w
  obtain ⟨u,p,e,a⟩ := Large.obtainMany (P:=Thin) (s:=t) (n:=192) (by omega)
  have m : Large s 192 (fun f => Thin f ∧ ArcBound 4 f) :=
    ⟨_,p.trans w,e,fun f j => ⟨a f j,q _ (p.sub j)⟩⟩
  have stop : ¬Large s 3 (fun f => (Thin f ∧ ArcBound 4 f) ∧ ¬center10 (widthEnd f)=4) := by
    rintro ⟨t,p,l,y⟩
    have L (f) (j : f∈t) : center10 (widthEnd f)= -4 := by
      obtain ⟨⟨k,b⟩,ne⟩ := y f j
      have := k.tail (i:=255) (j:=0) (by decide) (by decide)
      have := b.symm (i:=255) (j:=0) (by decide) (by decide)
      unfold widthEnd at *;unfold center10 at *;omega
    have pair (f g : Row) (M : Within [f,g] t) (eq : flip f=flip g) : False := by
      have a : f∈t := M.sub (by simp)
      have b : g∈t := M.sub (by simp)
      have g' := h.law (team f g (y f a).1.1 (y g b).1.1 eq) (M.trans p)
      change (widthEnd f+widthEnd g)%1024=8 at g'
      have := L f a;have := L g b
      unfold center10 at *;omega
    match t with
    | f::g::j::v =>
      by_cases k : flip f=flip g
      · exact pair f g ⟨_,List.Perm.refl _⟩ k
      by_cases r : flip f=flip j
      · exact pair f j ⟨g::v,(List.Perm.swap _ _ _).cons _⟩ r
      apply pair g j ⟨f::v,List.perm_middle (l₁:=[g,j])⟩
      revert k r;cases flip f <;> cases flip g <;> cases flip j <;> decide
    | [] | [_] | [_,_] => simp at l
  exact (m.refine stop (k:=190) (by decide)).reduce (Nat.le_refl _)
    (fun _ z => ⟨z.1.1,z.1.2,z.2⟩)


#print axioms Aligned.oriented
end RegisterLimit.Readout
