import LiftInduction
namespace RegisterLimit.Readout
open RegisterLimit.Weighted
variable {s t u v : List Row} {f g : Row} {x y a d z : Int} {b c : Bool}
variable {n m k : Nat}

variable {Q i j : Nat} {r w : Int}

theorem cohort (h : Calibrated Q s) :
    Large s (4*Q-187) (Cooperative Q) := by
  have v := h.limit (Within.refl s)
  have := h.big
  have := h.size
  have m : Large s (4*Q-45) Thin := Large.obtainMany (by omega)
  have j : Large s (4*Q-45) (fun f => Exceptional Q f ∨ Thin f ∧ ¬Exceptional Q f) := by
    refine m.reduce (Nat.le_refl _) ?_
    intro f e;by_cases p : Exceptional Q f
    · exact .inl p
    exact .inr ⟨e,p⟩
  exact (j.splitTwo (k:=143) (by omega)).resolve_left (fewExceptions h)

def grade (Q : Nat) (f : Row) (i : Nat) : Int :=
  (f.m i-f.m 0+Q)%(2*(Q:Int))-Q

def Graded (Q : Nat) (f : Row) := Cooperative Q f ∧ grade Q f 255=4

theorem Cooperative.arc (p : Cooperative Q f) (big : 128≤Q) (u : i≤255) :
    (f.m i-f.m 0)%(2*(Q:Int))=grade Q f i%(2*(Q:Int)) ∧ -4≤grade Q f i ∧ grade Q f i≤4 := by
  obtain ⟨z,r,l,k⟩ := shortArc (j:=0) big p.2 u (by decide)
  have w := congrPlus r (show (Q:Int)%(2*Q)=(Q:Int)%(2*Q) from rfl)
  rw [Int.emod_eq_of_lt (a:=z+Q) (by omega) (by omega)] at w
  unfold grade;rw [w,Int.add_sub_cancel];exact ⟨r,l,k⟩

theorem Cooperative.diff (p : Cooperative Q f) (big : 128≤Q) (l : i≤255) (k : j≤255) :
    (f.m i-f.m j)%(2*(Q:Int))=(grade Q f i-grade Q f j)%(2*(Q:Int)) ∧
      -4≤grade Q f i-grade Q f j ∧ grade Q f i-grade Q f j≤4 := by
  obtain ⟨r,u,v⟩ := p.arc big l
  obtain ⟨q,w,t⟩ := p.arc big k
  obtain ⟨z,m,a,c⟩ := shortArc big p.2 l k
  have y := congrPlus r (congrMinus q)
  rw [show f.m i-f.m 0+ -(f.m j-f.m 0)=f.m i-f.m j by omega,←Int.sub_eq_add_neg] at y
  have := nearUnique (m.symm.trans y) (by omega) (by omega)
  exact ⟨y,by omega,by omega⟩

theorem Graded.bounds (p : Graded Q f) (big : 128≤Q) (l : i≤255) :
    0≤grade Q f i ∧ grade Q f i≤4 := by
  have := (p.1.diff big l (j:=255) (by decide)).2
  have := p.2
  have := (p.1.arc big l).2
  omega

theorem Graded.same (p : Graded Q f) (h : Calibrated Q s)
    (l : i≤255) (k : j≤255) (z : grade Q f i=grade Q f j) : i≤j+51 := by
  apply Nat.le_of_not_gt
  intro t
  have w := congrDown (p.1.diff h.big l k).1 (downEight h)
  obtain ⟨a,y,q,_,u⟩ := p.1.1
  have e := u i j l (by omega)
  rw [q _ 0 (by omega),y] at e
  contradiction

theorem forwardRows (h : Calibrated Q s) : Large s (4*Q-189) (Graded Q) := by
  have stop : ¬Large s 3 (fun f => Cooperative Q f ∧ ¬grade Q f 255=4) := by
    rintro ⟨t,p,l,y⟩
    have L (f) (j : f∈t) : (widthEnd f)%(2*(Q:Int))=(-4:Int)%(2*(Q:Int)) := by
      obtain ⟨k,ne⟩ := y f j
      have := k.1.tail (i:=255) (j:=0) (by decide) (by decide)
      obtain ⟨r,a,b⟩ := k.arc h.big (i:=255) (by decide)
      have := congrDown r (downEight h)
      rw [show grade Q f 255= -4 by omega] at r
      exact r
    have pair (f g : Row) (M : Within [f,g] t) (eq : flip f=flip g) : False := by
      have a : f∈t := M.sub (by simp)
      have b : g∈t := M.sub (by simp)
      have w := h.law (team f g (y f a).1.1 (y g b).1.1 eq) (M.trans p)
      change (widthEnd f+widthEnd g)%(16*(Q:Int))=8 at w
      have := h.big
      have u := congrDown (w.trans (Int.emod_eq_of_lt (by decide)
        (show (8:Int)<16*Q by omega)).symm) (show 2*(Q:Int) ∣ 16*(Q:Int) from ⟨8,by omega⟩)
      have := nearUnique ((congrPlus (L f a) (L g b)).symm.trans u) (by omega) (by omega)
      omega
    match t with
    | f::g::j::v =>
      by_cases k : flip f=flip g
      · exact pair f g ⟨_,List.Perm.refl _⟩ k
      by_cases r : flip f=flip j
      · exact pair f j ⟨g::v,(List.Perm.swap _ _ _).cons _⟩ r
      apply pair g j ⟨f::v,List.perm_middle (l₁:=[g,j])⟩
      revert k r;cases flip f <;> cases flip g <;> cases flip j <;> decide
    | [] | [_] | [_,_] => simp at l
  exact (cohort h).refine (k:=4*Q-189) stop (by have := h.big;omega)

#print axioms forwardRows
end RegisterLimit.Readout
