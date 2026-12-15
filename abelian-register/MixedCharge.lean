import MixedReplace
namespace WordSum
open UniqueSum UniqueSum.Group
open Slope (mul mul_add delta delta_eq delta_spec cancelR imageLower imageExhaust shortCover)
open RegisterLower (rightZero cancel)
variable {G : Type} [Group G]
variable {A B C : G → Prop} {a b : Row G} {l r t : List (Row G)}
  {d e : G} {i j n m k L J : Nat}
namespace Mixed
variable {X Y D U : G → Prop} {x y z : G} {p q w : List G} {u v b c : Nat}

def Thin (a : Row G) := card a.set=a.n+2 ∧ ¬Directed a.set

def Progress (p : List G) (l : List (Row G)) :=
  (Lift p l ∧ 1≤l.length) ∨ price p l≤card (joint p l) ∨
  (price p l≤card (joint p l)+1 ∧ Periodic (joint p l))

theorem paid (g : Good p (a::l)) (m : Thin a)
    (pay : price p l≤card (joint p l)) : Progress p (a::l) := by
  by_cases b : price p (a::l)≤card (joint p (a::l))
  · exact .inr (.inl b)
  have e := spend g
  have q := m.1
  rw [priceCons] at b
  have tight : Critical (joint p l) a.set := by
    refine ⟨first _ _,base _,(goodCons.mp g).2.symm,?_⟩
    rw [plusSwap,←cons]
    omega
  rcases wordCritical (a:=a) tight (Nat.le_of_eq q) with d|s|t
  · exact (m.2 d).elim
  · obtain ⟨d,nz,f,h,k⟩ := s
    let w := (goodCons.mp g).1.walk
    have u := doubleWalk w d nz f h (first p l) (by
      intro i hi qi
      have v := w.belongs hi qi
      exact ⟨v.1,k _ v.1 v.2⟩)
    have := ceiling p l
    omega
  rw [plusSwap,←cons] at t
  exact .inr (.inr ⟨by rw [priceCons]; omega,t⟩)

theorem next (g : Good p (a::l)) (m : Thin a) (r : Progress p l) :
    Progress p (a::l) := by
  rcases r with ⟨s,k⟩|t|⟨z,y⟩
  · by_cases b : Lift p (a::l)
    · exact .inl ⟨b,by simp⟩
    have := more g s b
    have := ceiling p l
    exact .inr (.inl (by rw [priceCons]; omega))
  · exact paid g m t
  have := wind g y
  have := a.long
  exact .inr (.inl (by rw [priceCons]; omega))

theorem keep (g : Good p (r++l)) (m : ∀ a∈r, Thin a) (t : Progress p l) :
    Progress p (r++l) := by
  induction r with
  | nil => exact t
  | cons a r ih =>
    exact next g (m a (by simp)) (ih (goodCons.mp g).1 (fun x h => m x (by simp [h])))

/-- Criticality when A is added last restricts its cost when added first. -/
theorem start (g : Good p (a::l)) (h : Thin a) (c : Critical a.set (joint p l)) :
    Progress p [a] := by
  have ga : Good p [a] := by
    have u := (goodCons.mp g).1
    refine goodCons.mpr ⟨⟨u.1,trivial,nilApart _⟩,?_⟩
    rw [zeroRow]
    exact c.2.2.1.sub (subRight (member _) _)
  by_cases y : 2*p.length≤card (sums p)
  · exact paid (l:=[]) ga h (by rw [price,costNil,zeroRow,Nat.zero_add]; exact y)
  by_cases b : Lift p [a]
  · exact .inl ⟨b,by simp⟩
  right; left
  obtain ⟨d,L,w,f,t⟩ := lev g.1 (by omega)
  have u := w.size
  rw [t,raySize f] at y
  have ok := g.2.2.symm.sub (subRight (base a) (reach l))
  change apart (sums p) (reach l) at ok
  rw [t] at ok
  rw [joint,t,plusSwap (reach l)] at c
  have small : 2*L+a.n+1≤card (plus a.set (ray d L)) := by
    apply Nat.le_of_not_gt
    intro z
    rw [plusSwap] at z
    obtain ⟨v,k,e,r⟩ := extension (a:=a) f (by
      have m := (goodCons.mp ga).2
      rw [zeroRow,t] at m; exact m.symm) z
    apply b
    refine ⟨d,L,v,w,lettersOne k,by rwa [Nat.add_comm],?_⟩
    rw [cons,zeroRow,t,plusSwap,r,Nat.add_comm L]
  rw [cons,zeroRow,t,priceCons,price,costNil]
  have := h.1
  have := jumps f ok c (by omega)
  omega

#print axioms start

end Mixed
end WordSum
