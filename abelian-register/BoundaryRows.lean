import BoundaryFree
namespace WordSum
open UniqueSum UniqueSum.Group
open Slope (mul mul_add delta delta_eq delta_spec cancelR imageLower imageExhaust shortCover)
open RegisterLower (rightZero cancel)
variable {G : Type} [Group G]
variable {A B C : G → Prop} {a b : Row G} {l r t : List (Row G)}
  {d e : G} {i j n m k L J : Nat}
namespace Mixed
variable {X Y D U : G → Prop} {x y z : G} {p q w : List G} {u v b c : Nat}

/-- A directed long row cannot occur in a nonlinear family at the boundary
if another long row remains. -/
theorem directedLift (g : Good p (a::l)) (h : 1≤l.length)
    (sz : card (joint p (a::l))+1≤price p (a::l)) (v : Directed a.set) :
    Lift p (a::l) := by
  obtain ⟨d,n,f,s⟩ := v
  obtain ⟨t,e⟩ := replace g f s
  have r := rowSize a
  rw [s,raySize f] at r
  rw [priceCons] at sz
  have := ceiling p l
  have := a.long
  apply restoreBound s f e (by omega)
  apply inverse t
  rw [e,price,List.length_append,List.length_replicate]
  unfold price at sz
  omega

theorem boundaryRows (g : Good ([] : List G) l)
    (sz : card (joint [] l)+1≤price [] l) (np : ¬Periodic (joint [] l)) :
    Lift [] l := by
  induction l with
  | nil => exact ⟨0,0,0,.nil,.nil,fun i h b => by omega,by rw [zeroRow,←copies 0 0]; rfl⟩
  | cons a l ih =>
    by_cases e : l=[]
    · subst l
      rw [jointNil,one] at np sz
      simp only [price,costCons,costNil,List.length_nil] at sz
      obtain ⟨d,L,t,f,w⟩ := (minimal (a:=a) (by omega)).resolve_left np
      exact ⟨d,0,L,.nil,t,f,by rw [jointNil]; exact w⟩
    have pos : 1≤l.length := by
      have h := mt List.length_eq_zero_iff.mp e; omega
    apply Classical.byContradiction
    intro bad
    have nd : ¬Directed a.set := fun t => bad (directedLift g pos sz t)
    have rest := (goodCons.mp g).1
    have np' : ¬Periodic (joint [] l) := fun h => np (by rw [cons]; exact inheritPeriod h)
    have bound : price [] l≤card (joint [] l) := by
      apply Nat.le_of_not_gt
      intro low
      have := more g (ih rest (by omega) np') bad
      have := ceiling ([] : List G) l
      rw [priceCons] at sz; omega
    have u := spend g
    have s : card a.set=a.n+2 := by
      by_cases le : card a.set≤a.n+1
      · rcases minimal le with p|t
        · exact (np (by rw [cons,plusSwap]; exact inheritPeriod p)).elim
        exact (nd (forward t)).elim
      rw [priceCons] at sz; omega
    rcases paid g ⟨s,nd⟩ bound with h|h|h
    · exact bad h.1
    · omega
    exact np h.2

#print axioms directedLift
#print axioms boundaryRows

end Mixed
end WordSum
