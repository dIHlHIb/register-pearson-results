import SharpThreshold
namespace WordSum
open UniqueSum UniqueSum.Group
open Slope (mul mul_add delta delta_eq delta_spec cancelR imageLower imageExhaust shortCover)
open RegisterLower (rightZero cancel)
variable {G : Type} [Group G]
variable {A B C : G → Prop} {a b : Row G} {l r t : List (Row G)}
  {d e : G} {i j n m k L J : Nat}
variable {H K P Q X Y U V D : G → Prop} {x y z v w : G}

/-- Independent selection of arbitrary letters, with a flag for a nonempty
selection even when the sum is zero. -/
def pickRow (a : Row G) (f : Nat → Bool) : Nat → G
  | 0 => 0
  | i+1 => pickRow a f i + (if f i then delta (a.p (i+1)) (a.p i) else 0)

inductive AnyPick : List (Row G) → G → Prop → Prop where
  | nil : AnyPick [] 0 False
  | cons {a : Row G} {f : Nat → Bool} {l : List (Row G)} {x : G} {u : Prop} :
    AnyPick l x u →
      AnyPick (a::l) (pickRow a f a.n+x) ((∃ i, i<a.n ∧ f i=true) ∨ u)

theorem pickedRow (h : Coords a d n) (f : Nat → Bool) :
    ∃ i, i≤n ∧ pickRow a f a.n=mul d i ∧ ((∃ j, j<a.n ∧ f j=true) → 0<i) := by
  obtain ⟨c,z,rfl,s,p⟩ := h
  suffices ∀ k, k≤a.n → ∃ i, i≤c k ∧ pickRow a f k=mul d i ∧
      ((∃ j, j<k ∧ f j=true) → 0<i) from this _ (Nat.le_refl _)
  intro k u
  induction k with
  | zero => exact ⟨0,Nat.zero_le _,rfl,by rintro ⟨j,g,_⟩; omega⟩
  | succ k ih =>
    obtain ⟨i,hi,e,r⟩ := ih (by omega)
    have t := s k (k+1) (by omega) u
    rw [pickRow,e]
    split
    · have eq : delta (a.p (k+1)) (a.p k)=mul d (c (k+1)-c k) := by
        rw [delta_eq,p _ u,p _ (by omega),←mul_add,Nat.sub_add_cancel (by omega)]
      exact ⟨i+(c (k+1)-c k),by omega,by rw [eq,mul_add],fun _ => by omega⟩
    rename_i skip
    refine ⟨i,by omega,rightZero _,?_⟩
    rintro ⟨j,v,w⟩
    by_cases b : j=k
    · rw [b] at w; contradiction
    exact r ⟨j,by omega,w⟩

theorem subsetLift {u : Prop} (c : Letters d l L) (h : AnyPick l x u) :
    ∃ i, i≤L ∧ x=mul d i ∧ (u → 0<i) := by
  induction h generalizing L with
  | nil => cases c; exact ⟨0,by omega,rfl,False.elim⟩
  | @cons a f t v b _ ih =>
    cases c with
    | cons q r =>
      obtain ⟨i,hi,e,z⟩ := pickedRow q f
      obtain ⟨j,hj,g,p⟩ := ih r
      exact ⟨i+j,Nat.add_le_add hi hj,by rw [e,g,mul_add],fun b =>
        b.elim (fun x => by have := z x; omega) (fun x => by have := p x; omega)⟩

theorem arbitrary (h : safe l) (size : 2≤l.length) (small : card (reach l)+2≤cost l)
    {u : Prop} (sel : AnyPick l x u) : reach l x ∧ (u → x≠0) := by
  obtain ⟨d,L,c,f,s⟩ := inverse h size small
  obtain ⟨i,hi,rfl,z⟩ := subsetLift c sel
  rw [s]
  exact ⟨⟨i,hi,rfl⟩,fun b => f _ (z b) hi⟩

theorem ambient (h : safe l) (size : 2≤l.length)
    (small : (elems (G:=G)).length+2≤cost l) :
    ∃ d L, Letters d l L ∧ Free d L ∧ reach l=ray d L ∧ ∀ x, singleSpan d x := by
  have k := bound (reach l)
  obtain ⟨d,L,c,f,e⟩ := inverse h size (by change _≤cost l; omega)
  refine ⟨d,L,c,f,e,?_⟩
  intro x
  apply Classical.byContradiction
  intro no
  have inside (y) (g : reach l y) : singleSpan d y := by
    rw [e] at g
    obtain ⟨i,_,rfl⟩ := g
    exact mulSpan _ _
  let T (y : G) := reach l (x+y)
  have t : card T=card (reach l) := translateCard _ _
  have z : card (fun y => reach l y ∧ T y)≤0 := shortCover _ [] (by
    rintro y ⟨a,b⟩
    exact (no (((spanSub _).move (inside _ a)).mp (inside _ b))).elim)
  have u := inclExcl (reach l) T
  have p := bound (fun y => reach l y ∨ T y)
  have := massFloor l
  have := minimum h
  unfold cost at small
  omega

#print axioms arbitrary
#print axioms ambient

end WordSum
