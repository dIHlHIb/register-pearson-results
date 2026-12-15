import BoundaryRows
namespace WordSum
open UniqueSum UniqueSum.Group
open Slope (mul mul_add delta delta_eq delta_spec cancelR imageLower imageExhaust shortCover)
open RegisterLower (rightZero cancel)
variable {G : Type} [Group G]
variable {A B C : G → Prop} {a b : Row G} {l r t : List (Row G)}
  {d e : G} {i j n m k L J : Nat}
namespace Mixed
variable {X Y D U : G → Prop} {x y z : G} {p q w : List G} {u v b c : Nat}

theorem extendLetter (g : Good (x::p) l) (prev : Lift p l)
    (sm : card (joint (x::p) l)<2*(mass l+p.length+1)) : Lift (x::p) l := by
  obtain ⟨d,n,m,v,w,f,e⟩ := prev
  obtain ⟨r,t,q⟩ := goodFree.mp g
  have s := t.floor
  rw [e,raySize f] at s
  rw [e] at q
  rw [freeCons,plusSwap,e] at sm
  have b : ray d (m+n) x := by
    apply Classical.byContradiction
    intro no
    have cut := (path f).armsLower (path r) (origin _ _) (origin _ _) q.symm
      (show 0<1 by decide) (by
        change ¬ray d (m+n) (delta (mul x 1) (mul x 0))
        rw [(delta_eq (mul x 1) (mul x 0) x).mpr rfl]; exact no)
    omega
  obtain ⟨k,sz,rfl⟩ := b
  have pos : 0<k := by
    rcases Nat.eq_zero_or_pos k with rfl|h
    · exact (unit r (by omega) rfl).elim
    exact h
  obtain ⟨u,a⟩ := stride f r q.symm (by omega)
  rw [Nat.one_mul,show m+n+k=m+(k+n) by omega] at u a
  exact ⟨d,k+n,m,.cons pos rfl v,w,u,by rw [freeCons,plusSwap,e,a]⟩

/-- At the first mixed obstruction a nonstraight sumset has a nonzero
period. Equivalently the inverse theorem includes one further value for
aperiodic sumsets. The bound also includes the unrestricted base case. -/
theorem boundary (g : Good p l)
    (sm : card (joint p l)<price p l)
    (np : ¬Periodic (joint p l)) : Lift p l := by
  induction p with
  | nil => exact boundaryRows g sm np
  | cons x p ih =>
    by_cases s : card (joint (x::p) l)≤card (joint p l)+1
    · obtain ⟨h,v⟩ := repeatStep g s (fun r => np ⟨x,unit (goodFree.mp g).1 (by omega),r⟩)
      apply trim _ v
      apply inverse h
      simp only [price,List.length_cons] at sm ⊢
      omega
    have t := (goodFree.mp g).2.1
    have u := ceiling p l
    have e : price (x::p) l=price p l+2 := by
      simp only [price,List.length_cons]; omega
    rw [e] at sm
    exact extendLetter g (ih t (by omega) (fun h => np (by
      rw [freeCons]; exact inheritPeriod h))) (by omega)

theorem obstruction (g : Good p l)
    (sm : card (joint p l)≤price p l-1) (bad : ¬Lift p l) :
    card (joint p l)+1=price p l ∧ Periodic (joint p l) := by
  have := g.floor
  have u : ¬card (joint p l)+2≤price p l := fun h => bad (inverse g h)
  exact ⟨by omega,Classical.byContradiction fun h => bad (boundary g (by omega) h)⟩

#print axioms boundary
#print axioms obstruction

end Mixed
end WordSum
