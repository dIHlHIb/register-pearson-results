import HalfSwap
namespace RegisterLimit.Readout
variable {s t : List Row} {f : Row} {x y z w K U : Int} {b c : Bool}
variable {V : Bool → Int} {D : Nat}

variable {v d e u M : Int}
variable {g : Row} {i j a k : Nat}

theorem carry (n : Nat) (h : s.length≤n) (p : Safe s)
    (l : Run (s.map halve) x z b) (r : Run (s.map halve) y w c) (tag : b=c) :
    Checked s (x-y) (z-w) := by
  induction n generalizing s x y z w b c with
  | zero =>
    have : s=[] := List.eq_nil_of_length_eq_zero (by omega)
    subst s;cases l;cases r
    simp only [Int.sub_self];exact ⟨Move.nothing [],by decide,by decide,by decide,by decide⟩
  | succ n ih =>
    cases s with
    | nil =>
      cases l;cases r
      simp only [Int.sub_self];exact ⟨Move.nothing [],by decide,by decide,by decide,by decide⟩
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
          have ap := (inc.add f).sub p
          have check := ih (by omega) ap.tail.tail L R rfl
          have two := twinChange (ap.beginList (s:=[f,g]) (t:=t)) hi hj u v e o
          have q := extend (s:=[f,g]) ap two check
          rw [show (i:Int)+x-(j+y)=((i:Int)-j+((A:Int)-k))+(X-Y) by omega,
            show (halve f).m i+z-((halve f).m j+w)=
              ((halve f).m i-(halve f).m j+((halve g).m A-(halve g).m k))+(Z-W) by omega]
          exact (inc.add f).done q

def Bound (s : List Row) :=
  ∀ x y z w b, Run s x z b → Run s y w b → z-w≤511 ∧ net (x-y) (z-w)≤6524

theorem lifted (p : Safe s) : Bound (s.map halve) := by
  intro x y z w b l r
  have q := carry _ (Nat.le_refl _) p l r rfl
  exact ⟨q.2.2.1,q.2.2.2.1⟩
#print axioms carry
#print axioms lifted
end RegisterLimit.Readout
