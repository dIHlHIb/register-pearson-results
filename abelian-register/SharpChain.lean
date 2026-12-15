import SharpExit
namespace WordSum
open UniqueSum UniqueSum.Group
open Slope (mul mul_add delta delta_eq delta_spec cancelR imageLower imageExhaust shortCover)
open RegisterLower (rightZero cancel)
variable {G : Type} [Group G]
variable {A B C : G → Prop} {a b : Row G} {l r t : List (Row G)}
  {d e : G} {i j n m k L J : Nat}
variable {H K P Q X Y U V D : G → Prop} {x y z v w : G}

def singleSpan (x : G) := spanOf (fun y => y=x)

theorem genSelf (x : G) : singleSpan x x := gen rfl

theorem mulSpan (x : G) (j : Nat) : singleSpan x (mul x j) := by
  induction j with
  | zero => exact (spanSub _).zero
  | succ j ih => exact (spanSub _).add (genSelf x) ih

theorem rayEnd (bz : B 0) (out : ¬B (-x)) :
    ∃ n, Free x n ∧ (∀ z, ray x n z → B z) ∧ ¬B (mul x (n+1)) := by
  have good (n : Nat) : (∀ i, i≤n → B (mul x i)) → Free x n := by
    intro h i p u e
    cases i with
    | zero => omega
    | succ i =>
      rw [mulRight] at e
      exact out ((negEq e) ▸ h i (by omega))
  have find (n : Nat) :
      (∀ i, i≤n → B (mul x i)) ∨
      ∃ j, (∀ i, i≤j → B (mul x i)) ∧ ¬B (mul x (j+1)) := by
    induction n with
    | zero =>
      left
      intro i hi
      rw [show i=0 by omega]; exact bz
    | succ n ih =>
      rcases ih with h|h
      · by_cases b : B (mul x (n+1))
        · left
          intro i hi
          by_cases eq : i=n+1
          · rwa [eq]
          exact h _ (by omega)
        exact .inr ⟨_,h,b⟩
      exact .inr h
  rcases find (card B) with h|⟨j,h,q⟩
  · have t : card (ray x (card B))≤card B :=
      mono (by rintro _ ⟨i,g,rfl⟩; exact h i g)
    rw [raySize (good _ h)] at t; omega
  exact ⟨_,good _ h,by rintro _ ⟨i,g,rfl⟩; exact h i g,q⟩

theorem atomChain (a : Atom X B) (p : punct X x)
    (only : ∀ y, punct X y → y=x) :
    OutFull B (singleSpan x) ∧ ((∀ z, B z → singleSpan x z) → Directed B) := by
  have bz := a.crit.2.1
  have neg : ¬B (-x) := fun b => p.2 (a.crit.2.2.1 _ _ p.1 b (rn _)).1
  have pre (v) (hv : B v) (nz : v≠0) : B (v+ -x) := by
    have sz : card X≤2 := shortCover _ [0,x] (by
      intro y h
      by_cases e : y=0
      · simp [e]
      simp [only y ⟨h,e⟩])
    have z := a.crit.2.2.2
    let C (v : G) := B (v+ -x)
    have s : ∀ y, C y → plus X B y :=
      fun y hy => ⟨x,_,p.1,hy,by rw [add_comm,shiftFwd]⟩
    have size : card C=card B := by
      rw [←translateCard (-x) B]
      exact congrArg card (funext fun _ => by unfold C; rw [add_comm])
    have m := minusSize s
    let T (y : G) := plus X B y ∧ ¬C y
    have tz : T 0 := ⟨subRight a.crit.1 _ _ bz,by unfold C; rwa [zero_add]⟩
    have lo := positive tz
    apply Classical.byContradiction
    intro no
    have t := inc (A:=fun y => y=0) (B:=T) (by rintro _ rfl; exact tz)
      nz ⟨subRight a.crit.1 _ _ hv,no⟩
    have r := positive (A:=fun z : G => z=0) rfl
    change card C+card T=_ at m
    omega
  obtain ⟨n,f,sub,q⟩ := rayEnd bz neg
  let R (v : G) := B v ∧ ¬ray x n v
  have inv : period R (-x) := by
    apply invariant
    intro v hv
    have nz : v≠0 := fun h => hv.2 (h.symm ▸ origin _ _)
    refine ⟨pre v hv.1 nz,?_⟩
    rintro ⟨i,hi,e⟩
    have eq : v=mul x (i+1) := by rw [mulRight,←e,shiftFwd]
    by_cases t : i=n
    · rw [t] at eq; exact q (eq ▸ hv.1)
    exact hv.2 ⟨_,by omega,eq⟩
  have g : period R x := by simpa only [doubleNeg] using (perSub _).neg inv
  have h (y) (hy : singleSpan x y) : period R y :=
    hy _ (perSub _) (by rintro _ rfl; exact g)
  constructor
  · intro v hv out y hy
    exact ((h _ hy v).mp ⟨hv,by rintro ⟨i,_,rfl⟩; exact out (mulSpan _ i)⟩).1
  intro inside
  refine ⟨_,_,f,?_⟩
  funext v; apply propext
  refine ⟨?_,sub _⟩
  intro hv
  apply Classical.byContradiction
  intro no
  have r := (h v (inside _ hv) 0).mpr (by rw [zero_add]; exact ⟨hv,no⟩)
  exact r.2 (origin _ _)

#print axioms atomChain

end WordSum
