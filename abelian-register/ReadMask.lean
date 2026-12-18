import CrossExact
import GridPhase
namespace Slope.Grid
open UniqueSum UniqueSum.Group RegisterLower Counting
variable {G : Type} [Group G] {d : G} {e : Code G} {dec : G → Nat}
  {n i j x y k m h r D : Nat}
abbrev Mask := Nat → Bool
def bit (x j : Nat) := x/2^j%2
def costBits (b : Mask) := count 8 (fun j => (b j).toNat)
def reads (b : Nat → Mask) (n : Nat) := count n (fun i => costBits (b i))
def agree (b : Mask) (x y : Nat) := ∀ j, j<8 → b j=true → bit x j=bit y j
def LocalBits {α : Type} (b : Mask) (f : Nat → α) :=
  ∀ x y, x≤255 → y≤255 → agree b x y → f x=f y

/-- Only the final estimate needs to be determined by the chosen bits. -/
def Reads (n : Nat) (b : Nat → Mask) (e : Code G) (dec : G → Nat) :=
  ∀ x y, RegisterLower.Fits n 255 x → RegisterLower.Fits n 255 y →
    (∀ i, i<n → agree (b i) (x i) (y i)) → dec (msg n e x)=dec (msg n e y)

theorem restrictSame {b : Nat → Mask} (a : Reads n b e dec) (w : Register.Works n 255 D e dec) :
    ∃ f : Code G, Register.Works n 255 D f dec ∧ (∀ i, LocalBits (b i) (f i)) ∧
    ∀ x, RegisterLower.Fits n 255 x → dec (msg n e x)=dec (msg n f x) := by
  let part (i x y : Nat) := y≤255 ∧ agree (b i) x y
  have pick (i x : Nat) : ∃ y, x≤255 → part i x y ∧ ∀ z, part i x z → y≤z := by
    by_cases h : x≤255
    · obtain ⟨y,f,g⟩ := least (part i x) x ⟨h,fun _ _ _ => rfl⟩
      exact ⟨y,fun _ => ⟨f,g⟩⟩
    exact ⟨x,fun p => (h p).elim⟩
  let v := fun i x => (pick i x).choose
  have info (i x : Nat) (hx : x≤255) : part i x (v i x) ∧ ∀ z, part i x z → v i x≤z :=
    (pick i x).choose_spec hx
  refine ⟨fun i x => e i (v i x),?_,?_,?_⟩
  · intro x hx
    let y := fun i => v i (x i)
    have t := a x y hx (fun i hi => (info i _ (hx i hi)).1.1)
      (fun i hi => (info i _ (hx i hi)).1.2)
    have u := w x hx
    rw [t] at u
    exact u
  · intro i x y p q z
    have f := info i x p
    have g := info i y q
    exact congrArg (e i) (Nat.le_antisymm
    (f.2 _ ⟨g.1.1,fun j r s => (z j r s).trans (g.1.2 j r s)⟩)
    (g.2 _ ⟨f.1.1,fun j r s => (z j r s).symm.trans (f.1.2 j r s)⟩))
  intro x hx
  exact a x (fun i => v i (x i)) hx (fun i hi => (info i _ (hx i hi)).1.1)
    (fun i hi => (info i _ (hx i hi)).1.2)

theorem restrictBits {b : Nat → Mask} (a : Reads n b e dec) (w : Register.Works n 255 D e dec) :
    ∃ f : Code G, Register.Works n 255 D f dec ∧ ∀ i, LocalBits (b i) (f i) := by
  obtain ⟨f,g,l,_⟩ := restrictSame a w
  exact ⟨f,g,l⟩

variable {b : Mask} {f : Nat → G}
def edge (x j : Nat) :=
  x+2^j≤255 ∧ ∀ r : Fin 8, r.val≠j → bit x r=bit (x+2^j) r

instance (x j : Nat) : Decidable (edge x j) := by unfold edge; infer_instance

omit [Group G] in
theorem mustRead (a : LocalBits b f) (s : edge x j) (jump : f x≠f (x+2^j)) : b j=true := by
  apply Classical.byContradiction
  intro no
  exact jump (a _ _ (Nat.le_trans (Nat.le_add_right _ _) s.1) s.1
    (fun r hr hb => s.2 ⟨r,hr⟩ (by intro e; exact no (e ▸ hb))))

theorem three (q : ∀ j, 5≤j → j<8 → b j=true) : 3≤costBits b := by
  unfold costBits
  simp only [Counting.count, q 5 (by decide) (by decide),q 6 (by decide) (by decide),
    q 7 (by decide) (by decide),Bool.toNat_true]
  omega

#print axioms restrictBits
end Slope.Grid
