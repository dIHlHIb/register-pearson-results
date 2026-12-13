import ReservePrice

/-! The unused rows still have to pay for their own increments.
    A common progression may therefore be much shorter than half
    of the ambient group. -/
namespace Slope.Reserve
open UniqueSum UniqueSum.Group
open RegisterLower (cancel rightZero)
variable {G : Type} [Group G] {N J : Nat} {d : G}

theorem prepend {b g : List (RowN N G)} (s : Safe (b++g)) :
    total q b + card (Reach g)≤card (Reach (b++g)) := by
  induction b with
  | nil => simp [total]
  | cons a b ih =>
    have prior := ih (safe_tail (l:=[a]) s)
    have now := oneGrow (a:=a) (l:=b++g) s
    change q a+total q b+_≤card (Reach (a::(b++g)))
    omega

theorem compact {a : RowN N G} {g : List (RowN N G)} {L : Nat}
    (safe : Safe (a::g)) (span : Span g d L)
    (fits : J≤L) (room : card (Reach (a::g))<L+J+2) :
    ∀ x, B a x → ∃ i, i≤J ∧ x=mul d i := by
  intro x hx
  by_cases zero : x=0
  · exact ⟨0,Nat.zero_le _,zero⟩
  have ss := safe_tail (l:=[a]) safe
  suffices hit : ∃ i j, i≤L ∧ j≤J ∧ x+mul d i=mul d j by
    obtain ⟨i,j,hi,hj,eq⟩ := hit
    by_cases le : i≤j
    · refine ⟨j-i,by omega,cancelR _ _ (mul d i) ?_⟩
      rw [eq,←mul_add,Nat.sub_add_cancel le]
    obtain ⟨k,t,_⟩ := span (i-j) (by omega)
    have path := Trail.take hx zero t
    have z : x+mul d (i-j)=0 := by
      apply cancelR _ _ (mul d j)
      rw [add_assoc,←mul_add,Nat.sub_add_cancel (by omega),eq,zero_add]
    rw [z] at path
    have := safe _ path
    omega
  apply Classical.byContradiction
  intro no
  let u := fun i => if i≤J then mul d i else x+mul d (i-(J+1))
  have distinct (i j : Nat) (lt : i<j) (top : j<L+J+2) : u i≠u j := by
    unfold u
    intro eq
    split at eq <;> split at eq
    · exact injSpan ss span i j lt (by omega) eq
    · exact no ⟨_,_,by omega,by omega,eq.symm⟩
    · omega
    · exact injSpan ss span (i-(J+1)) (j-(J+1)) (by omega) (by omega)
        (cancel _ _ _ eq)
  have sub : ∀ z, imageN u (L+J+2) z → Reach (a::g) z := by
    rintro _ ⟨i,hi,rfl⟩
    unfold u
    split
    · obtain ⟨k,t,_⟩ := span i (by omega)
      exact ⟨k,Trail.skip t⟩
    · obtain ⟨k,t,_⟩ := span (i-(J+1)) (by omega)
      exact ⟨k+1,Trail.take hx zero t⟩
  have := Nat.le_trans (imageLower u _ distinct) (mono sub)
  omega

theorem addTotal (f : RowN N G → Nat) (u v : List (RowN N G)) :
    total f (u++v)=total f u+total f v := by
  rw [total,List.map_append,sumCat]
  rfl

theorem narrow {b g : List (Row G)}
    (s : Safe (b++g)) (coins : ∀ a∈g, Coin d a)
    (fits : J≤total q g)
    (budget : 5*(Group.elems (G:=G)).length+total RowN.r (b++g)+66 <
      66*(b++g).length+5*(J+2)) :
    ∀ a∈b, ∀ x, B a x → ∃ i, i≤J ∧ x=mul d i := by
  intro a ha
  obtain ⟨t,p⟩ := expose ha
  have perm : (b++g).Perm (t++(a::g)) :=
    (p.append_right g).trans (by rw [List.cons_append]; exact List.perm_middle.symm)
  have ok := safe_perm perm s
  have sg := safe_tail ok
  have span := (straightSpan (d:=d) (fun u h => (coins u h).2.1)).1
  apply compact sg span fits
  have size := Nat.le_trans (prepend ok) (bound _)
  have fee := bill (t++g)
  rw [addTotal,addTotal,List.length_append] at fee
  rw [totalPerm RowN.r perm,perm.length_eq,addTotal,List.length_append,List.length_cons] at budget
  change 5*(Group.elems (G:=G)).length+(total RowN.r t+(a.r+total RowN.r g))+66 <
    66*(t.length+(g.length+1))+5*(J+2) at budget
  omega

#print axioms compact
#print axioms narrow
end Slope.Reserve
