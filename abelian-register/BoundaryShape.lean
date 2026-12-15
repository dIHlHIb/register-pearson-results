import Boundary
namespace WordSum
open UniqueSum UniqueSum.Group
open Slope (mul mul_add delta delta_eq delta_spec cancelR imageLower imageExhaust shortCover)
open RegisterLower (rightZero cancel)
variable {G : Type} [Group G]
variable {A B C : G → Prop} {a b : Row G} {l r t : List (Row G)}
  {d e : G} {i j n m k L J : Nat}
namespace Mixed
variable {X Y D U : G → Prop} {x y z : G} {p q w : List G} {u v b c : Nat}

/-- The interval with just its penultimate point removed. -/
def notch (e : G) (L : Nat) (z : G) :=
  ∃ i, i≤L ∧ i+1≠L ∧ z=mul e i

theorem notchSum (e : G) (r : 3≤L) (s : 2≤J) :
    plus (notch e L) (notch e J)=notch e (L+J) := by
  funext z; apply propext
  constructor
  · rintro ⟨_,_,⟨i,u,v,rfl⟩,⟨j,w,b,rfl⟩,rfl⟩
    exact ⟨i+j,by omega,by omega,(mul_add _ _ _).symm⟩
  rintro ⟨i,u,v,rfl⟩
  have split : ∃ j k, j≤L ∧ j+1≠L ∧ k≤J ∧ k+1≠J ∧ i=j+k := by
    by_cases a : i+2≤L
    · exact ⟨i,0,by omega,by omega,by omega,by omega,by omega⟩
    by_cases b : L≤i
    · exact ⟨L,i-L,by omega,by omega,by omega,by omega,by omega⟩
    by_cases h : J=2
    · exact ⟨L-3,2,by omega,by omega,by omega,by omega,by omega⟩
    exact ⟨L-2,1,by omega,by omega,by omega,by omega,by omega⟩
  obtain ⟨j,k,a,b,c,d,q⟩ := split
  exact ⟨_,_,⟨j,a,b,rfl⟩,⟨k,c,d,rfl⟩,by rw [q,mul_add]⟩

theorem spikeSet (h : Spike e a) : a.set=notch e (a.n+2) := by
  have n := a.long
  funext z; apply propext; constructor
  · intro b
    obtain ⟨i,t,rfl⟩ := spikeBound h b
    exact ⟨i,by omega,by omega,rfl⟩
  rintro ⟨i,s,t,rfl⟩
  by_cases b : i=0
  · subst i; exact base _
  by_cases c : i=1
  · subst i
    right
    refine ⟨1,2,by omega,by omega,?_⟩
    rw [h 2 (by omega),h 1 (by omega),show edge a.n 2=3 by
      unfold edge; (repeat' split) <;> omega,show edge a.n 1=2 by
      unfold edge; (repeat' split) <;> omega,←mul_add]
  by_cases d : i=a.n+2
  · have r := pref a (Nat.le_refl a.n)
    rwa [h _ (by omega),show edge a.n a.n=i by unfold edge; (repeat' split) <;> omega] at r
  have r := pref a (i:=i-1) (by omega)
  rwa [h _ (by omega),show edge a.n (i-1)=i by unfold edge; (repeat' split) <;> omega] at r

theorem spikeSetAll (sp : ∀ a∈l, Spike e a) (pos : 1≤l.length) :
    reach l=notch e (cost l) := by
  induction l with
  | nil => simp at pos
  | cons a l ih =>
    have r := spikeSet (sp a (by simp))
    by_cases z : l=[]
    · subst l; rw [one,r,costCons,costNil]
    have s := mt List.length_eq_zero_iff.mp z
    have := a.long
    change plus a.set (reach l)=_
    rw [costCons,r,ih (fun a h => sp a (by simp [h])) (by omega)]
    exact notchSum _ (by omega) (by unfold cost; omega)

theorem spikeJoint (sp : ∀ a∈l, Spike e a) (pos : 1≤l.length) (u : Nat) :
    joint (List.replicate u (mul e 2)) l=notch e (cost l+2*u) := by
  induction u with
  | zero => rw [List.replicate_zero,jointNil,Nat.mul_zero,Nat.add_zero,spikeSetAll sp pos]
  | succ u ih =>
    have two : ray (mul e 2) 1=notch e 2 := by
      funext z; apply propext; constructor
      · intro h
        rcases eitherStep h with rfl|rfl
        · exact ⟨0,by omega,by omega,rfl⟩
        exact ⟨2,by omega,by omega,rfl⟩
      rintro ⟨i,b,c,rfl⟩
      rcases Nat.eq_zero_or_pos i with rfl|t
      · exact origin _ _
      rw [show i=2 by omega]; exact single _
    rw [List.replicate_succ,freeCons,plusSwap,two,ih,Nat.mul_succ,←Nat.add_assoc]
    have := massFloor l
    exact notchSum _ (by unfold cost; omega) (by omega)
#print axioms spikeJoint


theorem notchGap (f : Free e L) (p : 3≤L) : ¬notch e L (mul e (L-1)) := by
  rintro ⟨i,h,t,r⟩
  have := f.inj (by omega) h r
  omega

theorem notchAperiodic (f : Free e L) (p : 3≤L) : ¬Periodic (notch e L) := by
  rintro ⟨d,nz,h⟩
  have hy : notch e L d := by
    simpa only [zero_add] using (h 0).mp ⟨0,by omega,by omega,rfl⟩
  obtain ⟨i,u,_,rfl⟩ := hy
  have pos : 0<i := by
    rcases Nat.eq_zero_or_pos i with rfl|t
    · exact (nz rfl).elim
    exact t
  have gap := notchGap f p
  have top : i=L := by
    apply Classical.byContradiction
    intro no
    have r := (h _).mp (show notch e L (mul e (L-1-i)) from
      ⟨_,by omega,by omega,rfl⟩)
    rw [←mul_add,show L-1-i+i=L-1 by omega] at r
    exact gap r
  subst i
  have q := (h _).mp (show notch e L (mul e 1) from ⟨_,by omega,by omega,rfl⟩)
  obtain ⟨j,b,_,eq⟩ := q
  have z : j=0 := by
    rcases Nat.eq_zero_or_pos j with rfl|v
    · rfl
    have r : mul e L=mul e (j-1) := by
      apply cancel (mul e 1) _ _
      rw [eq,←mul_add,show 1+(j-1)=j by omega]
    have := f.inj (Nat.le_refl _) (by omega) r
    omega
  apply gap
  apply (h _).mpr
  have w : mul e (L-1)+mul e L=mul e (L-2) := by
    rw [show L-1=L-2+1 by omega,mul_add,add_assoc,eq,z]
    exact rightZero _
  rw [w]
  exact ⟨_,by omega,by omega,rfl⟩

/-- The endpoint of a lift reflects the interval into itself. This fails
for a set with a gap immediately before its endpoint. -/
theorem notchFailure (f : Free e L) (p : 3≤L)
    (s : notch e L=ray d k) (endpt : mul d k=mul e L) : False := by
  have r : notch e L (mul e 1) := ⟨_,by omega,by omega,rfl⟩
  rw [s] at r
  obtain ⟨i,h,t⟩ := r
  have w : mul e (L-1)=mul d (k-i) := by
    apply cancelR _ _ (mul e 1)
    rw [←mul_add,show L-1+1=L by omega,t,←mul_add,Nat.sub_add_cancel h,endpt]
  apply notchGap f p
  rw [s]
  exact ⟨_,by omega,w⟩

#print axioms notchAperiodic
#print axioms notchFailure

end Mixed
end WordSum
