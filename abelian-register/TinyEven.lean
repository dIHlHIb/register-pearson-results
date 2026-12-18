import TinyShape
namespace RegisterLimit.Readout.Cut
open RegisterLimit.Weighted RegisterLimit.Binary
variable {s t u v : List Row} {f g : Row} {x y a d z M w r : Int} {b c : Bool}
variable {n m k i j Q : Nat}

theorem Twin.twist (h : Twin f g) (b : Bool) : Twin (shear b f) (shear b g) := by
  obtain ⟨x,p,q⟩ := h.odds
  have z (f : Row) (k : Sized f) : Sized (shear b f) := by
    obtain ⟨g,e,rfl⟩ := k
    exact ⟨⟨g.m,(shear b ⟨coord g,g.bit⟩).bit⟩,e,rfl⟩
  exact ⟨z _ h.left,z _ h.right,h.neg.shear b,h.zero.shear b,h.two.shear b,
    h.six.shear b,h.eight.shear b,_,p.shear b,q.shear b⟩

def EvenList (s : List Row) (n : Nat) :=
  ∀ {d : Int}, -6*(n:Int)+12≤d → d≤8*(n:Int) → d%2=0 →
    Offer s d false (if d≤2*(n:Int) then 102*(n:Int)+52*d else 102*(n:Int)+50*d)

theorem twoTwins {j k : Row} (p : Twin f g) (q : Twin j k) : EvenList [f,g,j,k] 2 := by
  intro d l u e
  rcases show d=0 ∨ d=2 ∨ d=4 ∨ d=6 ∨ d=8 ∨ d=10 ∨ d=12 ∨ d=14 ∨ d=16 by omega with h|h|h|h|h|h|h|h|h <;> subst d
  · exact (p.zero.add q.zero).down (by decide)
  · exact (p.zero.add q.two).down (by decide)
  · exact (p.two.add q.two).down (by decide)
  · exact (p.zero.add q.six).down (by decide)
  · exact (p.zero.add q.eight).down (by decide)
  · exact (p.two.add q.eight).down (by decide)
  · exact (p.six.add q.six).down (by decide)
  · exact (p.six.add q.eight).down (by decide)
  · exact (p.eight.add q.eight).down (by decide)

theorem extension (h : Twin f g) (m : 2≤n) (ih : EvenList s n) : EvenList (f::g::s) (n+1) := by
  intro d l u e
  by_cases a : d<0
  · have r := (h.neg).add (ih (d:=d-(-6)) (by omega) (by omega) (by omega))
    rw [show (-6:Int)+(d-(-6))=d by omega] at r
    apply r.down;split <;> split <;> omega
  by_cases b : d=0
  · have r := (h.zero).add (ih (d:=d-(0)) (by omega) (by omega) (by omega))
    rw [show (0:Int)+(d-(0))=d by omega] at r
    apply r.down;split <;> split <;> omega
  by_cases c : d≤2*((n:Int)+1)
  · have r := (h.two).add (ih (d:=d-(2)) (by omega) (by omega) (by omega))
    rw [show (2:Int)+(d-(2))=d by omega] at r
    apply r.down;split <;> split <;> omega
  · have r := (h.eight).add (ih (d:=d-(8)) (by omega) (by omega) (by omega))
    rw [show (8:Int)+(d-(8))=d by omega] at r
    apply r.down;split <;> split <;> omega

inductive Crew : Nat → List Row → Prop
  | nil : Crew 0 []
  | cons {n s f g} (p : Twin f g) (q : Crew n s) : Crew (n+1) (f::g::s)

theorem Crew.even (h : Crew n s) (k : 2≤n) (b : Bool) :
    EvenList (s.map (shear b)) n := by
  induction h with
  | nil => omega
  | @cons n s f g a p ih =>
    by_cases v : 2≤n
    · exact extension (a.twist b) v (ih v)
    have : n=1 := by omega
    subst n
    cases p with
    | cons z q => cases q;exact twoTwins (a.twist b) (z.twist b)

#print axioms Crew.even
end RegisterLimit.Readout.Cut
