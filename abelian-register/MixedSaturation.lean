import MixedFree
namespace WordSum
open UniqueSum UniqueSum.Group
open Slope (mul mul_add delta delta_eq delta_spec cancelR imageLower imageExhaust shortCover)
open RegisterLower (rightZero cancel)
variable {G : Type} [Group G]
variable {A B C : G → Prop} {a b : Row G} {l r t : List (Row G)}
  {d e : G} {i j n m k L J : Nat}
namespace Mixed
variable {X Y D U : G → Prop} {x y z : G} {p q w : List G} {u v b c : Nat}

/-- A critical pair cannot be thickened while keeping the same
sumset and the unique representation of zero. -/
theorem maximal (h : Critical A B) (out : ¬A z)
    (all : ∀ y, B y → plus A B (z+y) ∧ z+y≠0) : False := by
  let D (x : G) := A x ∨ x=z
  have sub (x) (v : A x) : D x := .inl v
  have eq : card (plus D B)≤card (plus A B) := by
    apply mono
    rintro _ ⟨x,y,g,b,rfl⟩
    rcases g with a|rfl
    · exact ⟨_,_,a,b,rfl⟩
    exact (all _ b).1
  have u := scherk D B (sub _ h.1) h.2.1 (by
    rintro x y (hx|rfl) hy e
    · exact h.2.2.1 _ _ hx hy e
    exact ((all _ hy).2 e).elim)
  have := inc sub out (.inr rfl)
  have := h.2.2.2
  omega

def Exit (A : G → Prop) (d x : G) := A x ∧ ¬A (x+d)

/-- In a critical pair whose partner contains the interval as a summand,
every exit must be followed by u missing points. -/
theorem hole (f : Free d u) (ok : apart (ray d u) X) (h : Critical A (plus (ray d u) X))
    (g : Exit A d x) (p : 0<j) (q : j≤u) : ¬A (x+mul d j) := by
  intro next
  apply maximal h g.2
  rintro _ ⟨_,z,⟨i,hi,rfl⟩,hz,rfl⟩
  obtain ⟨v,w,hv,pw,hw,e⟩ : ∃ v w, A v ∧ 0<w ∧ w≤u ∧
      x+d+mul d i=v+mul d w := by
    rw [add_assoc,←show mul d (i+1)=d+mul d i from rfl]
    by_cases b : i<u
    · exact ⟨_,i+1,g.1,by omega,by omega,rfl⟩
    exact ⟨_,i+1-j,next,by omega,by omega,by
      rw [add_assoc,←mul_add,show j+(i+1-j)=i+1 by omega]⟩
  rw [←add_assoc,e,add_assoc]
  have t : plus (ray d u) X (mul d w+z) := ⟨_,_,⟨w,hw,rfl⟩,hz,rfl⟩
  refine ⟨⟨_,_,hv,t,rfl⟩,?_⟩
  intro bad
  have eq := (h.2.2.1 _ _ hv t bad).2
  apply f w pw hw
  exact (ok _ _ ⟨w,hw,rfl⟩ hz eq).1


theorem tails (h : plus A (ray d u) z) (no : ¬A z) :
    ∃ x i, Exit A d x ∧ 0<i ∧ i≤u ∧ z=x+mul d i := by
  obtain ⟨x,_,hx,⟨i,hi,rfl⟩,rfl⟩ := h
  induction i generalizing x with
  | zero => exact (no (by rwa [show mul d 0=0 from rfl,rightZero])).elim
  | succ i ih =>
    by_cases g : A (x+d)
    · rw [show mul d (i+1)=d+mul d i from rfl,←add_assoc] at no ⊢
      exact ih _ g (by omega) no
    exact ⟨x,_,⟨hx,g⟩,by omega,hi,rfl⟩

theorem twoExits (sz : card A+u<card (plus A (ray d u))) :
    ∃ x y, Exit A d x ∧ Exit A d y ∧ x≠y := by
  let Z (z : G) := plus A (ray d u) z ∧ ¬A z
  have e : card A+card Z=card (plus A (ray d u)) := minusSize (subLeft A (origin _ _))
  have first : ∃ z, Z z := by
    apply Classical.byContradiction; intro bad
    have t := shortCover Z [] (fun z hz => (bad ⟨z,hz⟩).elim)
    simp at t; omega
  obtain ⟨z,hz⟩ := first
  obtain ⟨x,_,hx,_⟩ := tails hz.1 hz.2
  apply Classical.byContradiction
  intro bad
  have t := shortCover Z ((List.range u).map (fun i => x+mul d (i+1))) (by
    intro z g
    obtain ⟨y,i,hy,p,q,rfl⟩ := tails g.1 g.2
    have same : x=y := Classical.byContradiction (fun n => bad ⟨_,_,hx,hy,n⟩)
    exact List.mem_map.mpr ⟨i-1,List.mem_range.mpr (by omega),by
      rw [same,show i-1+1=i by omega]⟩)
  simp at t; omega

theorem jumps (f : Free d u) (ok : apart (ray d u) X)
    (h : Critical A (plus (ray d u) X)) (sz : card A+u<card (plus A (ray d u))) :
    card A+2*u≤card (plus A (ray d u)) := by
  obtain ⟨x,y,hx,hy,ne⟩ := twoExits sz
  let z (i : Nat) := if i<u then x+mul d (i+1) else y+mul d (i-u+1)
  have sep {w v : G} {i j : Nat} (hw : Exit A d w) (hv : Exit A d v)
      (hi : i≤u) (hj : j≤u) (eq : w+mul d i=v+mul d j) : i=j ∧ w=v := by
    have sp {w v : G} {i j : Nat} (hw : Exit A d w) (hv : Exit A d v)
        (hj : j≤u) (lt : i<j) (eq : w+mul d i=v+mul d j) : False := by
      have q : v+mul d (j-i)=w := cancelR _ _ (mul d i) (by
        rw [add_assoc,←mul_add,Nat.sub_add_cancel (by omega),eq])
      exact hole f ok h hv (show 0<j-i by omega) (by omega) (q.symm ▸ hw.1)
    rcases Nat.lt_trichotomy i j with t|rfl|t
    · exact (sp hw hv hj t eq).elim
    · exact ⟨rfl,cancelR _ _ _ eq⟩
    exact (sp hv hw hi t eq.symm).elim
  have low := imageLower z (2*u) (by
    intro i j lt hi eq
    unfold z at eq
    split at eq <;> split at eq
    · have := sep hx hx (by omega) (by omega) eq; omega
    · exact ne (sep hx hy (by omega) (by omega) eq).2
    · omega
    have := sep hy hy (by omega) (by omega) eq; omega)
  rw [←minusSize (subLeft A (origin d u))]
  apply Nat.add_le_add_left
  apply Nat.le_trans low
  apply mono
  rintro _ ⟨i,hi,rfl⟩
  unfold z
  split
  · exact ⟨⟨_,_,hx.1,⟨i+1,by omega,rfl⟩,rfl⟩,hole f ok h hx (by omega) (by omega)⟩
  exact ⟨⟨_,_,hy.1,⟨i-u+1,by omega,rfl⟩,rfl⟩,hole f ok h hy (by omega) (by omega)⟩

#print axioms jumps

end Mixed
end WordSum
