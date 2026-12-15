import MixedBase
namespace WordSum
open UniqueSum UniqueSum.Group
open Slope (mul mul_add delta delta_eq delta_spec cancelR imageLower imageExhaust shortCover)
open RegisterLower (rightZero cancel)
variable {G : Type} [Group G]
variable {A B C : G → Prop} {a b : Row G} {l r t : List (Row G)}
  {d e : G} {i j n m k L J : Nat}
namespace Mixed
variable {X Y D U : G → Prop} {x y z : G} {p q w : List G} {u v b c : Nat}

theorem apartRay (f : Free d (n+m)) : apart (ray d n) (ray d m) := by
  rintro _ _ ⟨i,hi,rfl⟩ ⟨j,hj,rfl⟩ t
  rw [←mul_add] at t
  have z : i+j=0 := by
    apply Classical.byContradiction
    intro q
    exact f _ (by omega) (by omega) t
  rw [show i=0 by omega,show j=0 by omega]
  exact ⟨rfl,rfl⟩

theorem validCopies (f : Free d n) : valid (List.replicate n d) := by
  induction n with
  | zero => exact trivial
  | succ n ih =>
    rw [List.replicate_succ,valid,copies]
    exact ⟨fun i h g => f i h (by omega),ih (fun i h g => f i h (by omega)),
      apartRay (by rwa [Nat.add_comm])⟩

def Ordered (p : List G) := ∃ d L, Weights d p L ∧ Free d L ∧ sums p=ray d L

theorem sameOrder (h : valid p) (u : ∀ x∈p, x=d) : Ordered p := by
  have m : p=List.replicate p.length d := by
    induction p with
    | nil => rfl
    | cons x p ih =>
      rw [List.length_cons,List.replicate_succ,←ih h.2.1 (fun y a => u y (by simp [a]))]
      rw [u x (by simp)]
  rw [m] at h ⊢
  let n := p.length
  suffices ∀ n, valid (List.replicate n d) → Weights d (List.replicate n d) n ∧ Free d n from
    ⟨d,n,(this n h).1,(this n h).2,copies _ _⟩
  clear m u h n
  intro n g
  induction n with
  | zero => exact ⟨.nil,fun _ a b => by omega⟩
  | succ n ih =>
    rw [List.replicate_succ,valid,copies] at g
    refine ⟨?_,?_⟩
    · rw [List.replicate_succ,Nat.add_comm n 1]
      exact .cons (by omega) (rightZero d).symm (ih g.2.1).1
    intro i h u z
    cases i with
    | zero => omega
    | succ i =>
      exact unit g.1 (by omega) (g.2.2 d _ (single _) ⟨i,by omega,rfl⟩ z).1

theorem growOne (g : valid (x::p)) (h : Ordered p)
    (small : card (sums (x::p))<2*(x::p).length) : Ordered (x::p) := by
  obtain ⟨d,L,c,f,e⟩ := h
  have r := c.size
  rw [valid,e] at g
  rw [List.length_cons,sums,e,plusSwap] at small
  have b : ray d L x := by
    apply Classical.byContradiction
    intro no
    have cut := (path f).armsLower (path g.1) (origin _ _) (origin _ _) g.2.2.symm
      (show 0<1 by decide) (by
        change ¬ray d L (delta (mul x 1) (mul x 0))
        rw [(delta_eq (mul x 1) (mul x 0) x).mpr rfl]; exact no)
    omega
  obtain ⟨k,sz,rfl⟩ := b
  have pos : 0<k := by
    rcases Nat.eq_zero_or_pos k with rfl|h
    · exact (unit g.1 (by omega) rfl).elim
    exact h
  obtain ⟨t,a⟩ := stride f g.1 g.2.2.symm (by omega)
  rw [Nat.one_mul,Nat.add_comm] at t a
  exact ⟨_,_,.cons pos rfl c,t,by rw [sums,e,plusSwap,a]⟩

theorem missing (h : valid (x::p)) : ¬sums p (total (x::p)) := by
  intro b
  obtain ⟨y,hy,e⟩ := complement b
  rw [total,add_comm x,add_assoc] at e
  exact unit h.1 (by omega) (h.2.2 x y (single x) hy (cancel _ _ _ (e.trans (rightZero _).symm))).1

theorem predecessor (h : valid (x::p)) (sz : card (sums (x::p))≤card (sums p)+1)
    (b : sums (x::p) y) (nz : y≠0) : sums p (y+ -x) ∧ y+ -x≠total (x::p) := by
  let D (z : G) := sums p (-x+z)
  have sub (z) (g : D z) : sums (x::p) z :=
    ⟨x,_,single _,g,by rw [←add_assoc,rn,zero_add]⟩
  have nd : ¬D 0 := fun g => unit h.1 (by omega) (h.2.2 x _ (single _) g
    (by rw [←add_assoc,rn,zero_add])).1
  have incD (z) (g : D z) : D z ∨ z=0 := .inl g
  have incS (z) (g : D z ∨ z=0) : sums (x::p) z := g.elim (sub _) (fun e => e ▸ bottom _)
  have m := inc incD nd (.inr rfl)
  have c : card D=card (sums p) := translateCard _ _
  have w := (exhaust incS (by omega) y b).resolve_right nz
  unfold D at w
  rw [add_comm] at w
  exact ⟨w,fun e => missing h (e ▸ w)⟩


/-- Lev's free-letter threshold, with the zero sum counted. -/
theorem lev (h : valid p) (s : card (sums p)<2*p.length) : Ordered p := by
  generalize e : p.length=n
  induction n using Nat.strongRecOn generalizing p with
  | ind n ih =>
    apply Classical.byContradiction
    intro bad
    have pred (x y : G) (hx : x∈p) (hy : sums p y) (ny : y≠0) :
        sums p (y+ -x) ∧ y+ -x≠total p ∧ (sums p (-x) → -x=total p) := by
      obtain ⟨a,b,rfl⟩ := List.append_of_mem hx
      have perm : (a++x::b).Perm (x::(a++b)) := List.perm_middle
      have t := permSums perm
      have u := perm.length_eq.symm.trans e
      have g := t.2.2.mp h
      rw [t.1,perm.length_eq] at s
      have nlow : 2*(a++b).length≤card (sums (a++b)) := by
        apply Nat.le_of_not_gt
        intro lt
        have v := growOne g (ih _ (by simp at u; simp; omega) g.2.1 lt rfl) s
        obtain ⟨d,L,c,f,w⟩ := v
        exact bad ⟨d,L,c.perm perm.symm,f,t.1.trans w⟩
      rw [List.length_cons] at s
      rw [t.1] at hy
      obtain ⟨r,k⟩ := predecessor g (by omega) hy ny
      rw [t.1,t.2.1]
      let D := sums (a++b)
      let T := total (x::(a++b))
      have sub (z) (hz : D z) : sums (x::(a++b)) z := subRight (origin _ _) _ _ hz
      have m (z) (hz : D z ∨ z=T) : sums (x::(a++b)) z :=
        hz.elim (sub _) (fun b => b ▸ allTaken _)
      have extra := inc (fun z (hz : D z) => (show D z ∨ z=T from .inl hz)) (missing g) (.inr rfl)
      refine ⟨sub _ r,k,fun hn => (exhaust m (by unfold D at *; omega) _ hn).resolve_left ?_⟩
      exact fun w => unit g.1 (by omega) (g.2.2 x _ (single _) w (rn _)).1
    cases p with
    | nil => simp at s
    | cons x p =>
      have hx : x∈x::p := by simp
      apply bad
      apply sameOrder (d:=x) h
      intro y hy
      apply Classical.byContradiction
      intro ne
      have b := pred x y hx (takes hy) (by
        obtain ⟨l,r,a⟩ := List.append_of_mem hy
        have m := h
        rw [a] at m
        exact unit (((permSums List.perm_middle).2.2.mp m).1) (by omega))
      have z := pred y (y+ -x) hy b.1 (fun e => ne (by
        have v := negEq e; rwa [doubleNeg] at v))
      rw [add_comm y, shiftBack] at z
      exact z.2.1 (b.2.2 z.1)

#print axioms lev

end Mixed
end WordSum
