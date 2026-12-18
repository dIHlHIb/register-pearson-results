import StackPair
namespace RegisterLimit.Readout
open RegisterLimit.Weighted
variable {s t u v : List Row} {f g : Row} {x y a d z : Int} {b c : Bool}
variable {n m k : Nat}

namespace StackLift
variable {v e M K w : Int} {i j a k : Nat}
def Checked (s : List Row) (v d K M : Int) :=
  Move s v d ∧ -M≤d ∧ d≤M ∧ v+credit (-d)≤K ∧ -v+credit d≤K

theorem zeroStep (p : Rule s K M) : Checked s 0 0 K M := by
  have m := p.width
  exact ⟨Move.nothing _,by omega,by omega,p.bound (Move.nothing _) (by decide) (by decide)⟩

theorem bigCredit (l : 340≤d) : 12000≤credit d := by
  unfold credit;rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)];omega

theorem stop (p : Rule s K M) (q : Move s (x+y) (d+e))
    (h : -510≤x) (k : d≤140) (v : e≤M) (u : -y+credit e≤K) : d+e≤M := by
  apply Int.le_of_not_gt;intro no
  have := p.cost;have := p.width
  have := bigCredit (d:=e) (by omega)
  by_cases a : d+e≤512
  · have := p.edge _ _ q no a;omega
  have := p.test _ _ q.shift (by omega) (by omega)
  have := bigCredit (d:=-(d+e-1024)) (by omega)
  omega

theorem extend (p : Rule (s++t) K M) (h : SmallStep s v d) (l : Checked t x e K M) :
    Checked (s++t) (v+x) (d+e) K M := by
  obtain ⟨m,a,b,c,r⟩ := h
  obtain ⟨n,g,i,j,k⟩ := l
  have q := m.plus n
  have fwd := stop p q a r i k
  have rev := stop p (m.flip.plus n.flip) (by omega) (by omega) (by omega) (by omega)
  have := p.width
  exact ⟨q,by omega,fwd,p.bound q (by omega) (by omega)⟩

theorem carry (n : Nat) (h : s.length≤n) (p : Rule s K M)
    (l : Run (s.map halve) x z b) (r : Run (s.map halve) y w c) (tag : b=c) :
    Checked s (x-y) (z-w) K M := by
  induction n generalizing s x y z w b c with
  | zero =>
    have : s=[] := List.eq_nil_of_length_eq_zero (by omega)
    subst s;cases l;cases r
    simp only [Int.sub_self];exact zeroStep p
  | succ n ih =>
    cases s with
    | nil =>
      cases l;cases r
      simp only [Int.sub_self];exact zeroStep p
    | cons f s =>
      rw [List.length_cons] at h
      rw [List.map_cons] at l r
      cases l with
      | @cons _ _ x z b i hi l =>
        cases r with
        | @cons _ _ y w c j hj r =>
          change xor (f.bit i) b=xor (f.bit j) c at tag
          by_cases e : f.bit i=f.bit j
          · rw [e] at tag
            have a : b=c := by revert tag;cases f.bit j <;> cases b <;> cases c <;> decide
            have u := ih (by omega) p.tail l r a
            have q := extend (s:=[f]) p (singleChange p.one hi hj e) u
            rw [show (i:Int)+x-(j+y)=(i:Int)-j+(x-y) by omega,
              show (halve f).m i+z-((halve f).m j+w)=
                (halve f).m i-(halve f).m j+(z-w) by omega]
            exact q
          have a : b≠c := by
            revert e tag
            cases f.bit i <;> cases f.bit j <;> cases b <;> cases c <;> decide
          obtain ⟨g,t,A,k,X,Y,Z,W,B,m,inc,u,v,o,L,R,j1,j2,j3,j4⟩ := pull halve l r a
          have ap := p.sub (inc.add f)
          have check := ih (by omega) ap.tail.tail L R rfl
          have two := twinChange (ap.left (s:=[f,g]) (t:=t)) hi hj u v e o
          have q := extend (s:=[f,g]) ap two check
          rw [show (i:Int)+x-(j+y)=((i:Int)-j+((A:Int)-k))+(X-Y) by omega,
            show (halve f).m i+z-((halve f).m j+w)=
              ((halve f).m i-(halve f).m j+((halve g).m A-(halve g).m k))+(Z-W) by omega]
          exact ⟨(inc.add f).move q.1,q.2⟩


def Limited (s : List Row) (K M : Int) :=
  ∀ x y z w b, Run s x z b → Run s y w b → z-w≤M ∧ x-y+credit (-(z-w))≤K

theorem lifted (p : Rule s K M) : Limited (s.map halve) K M := by
  intro x y z w b l r
  have q := carry _ (Nat.le_refl _) p l r rfl
  exact ⟨q.2.2.1,q.2.2.2.1⟩
end StackLift

#print axioms StackLift.lifted
end RegisterLimit.Readout
