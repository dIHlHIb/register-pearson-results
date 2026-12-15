import JointBuild
namespace GridCost
variable {n k i j w : Nat} {H F : Nat → Nat}
variable [NeZero w] {s : List (Gate w)} {g : Gate w}
variable {Q : Nat → Nat → Prop}

def Family (s : List (Gate w)) (Q : Nat → Nat → Prop) :=
  ∀ i j, Q i j → Solves s (i+2) (j+2)

/-- The union of the anchored rectangles is exactly the region y < H(x). -/
def Hull (Q : Nat → Nat → Prop) (H : Nat → Nat) :=
  ∀ x y, y<H x ↔ ∃ i j, Q i j ∧ x≤i ∧ y≤j

theorem hullExists (l : ∀ i j, Q i j → i+j<n) : ∃ H, Hull Q H := by
  let P (k v : Nat) := ∀ i j, Q i j → k≤i → j<v
  have m (k) : ∃ d, P k d ∧ ∀ e, P k e → d≤e := by
    apply leastNat _ n
    intro i j p _
    have := l i j p;omega
  refine ⟨fun k => Classical.choose (m k),?_⟩
  intro k y
  have z := Classical.choose_spec (m k)
  constructor
  · intro h
    by_cases r : ∃ i j, Q i j ∧ k≤i ∧ y≤j
    · exact r
    have b : P k y := by
      intro i j p u
      exact Nat.lt_of_not_ge (fun v => r ⟨i,j,p,u,v⟩)
    exact (Nat.not_lt_of_ge (z.2 y b) h).elim
  rintro ⟨i,j,p,a,b⟩
  exact Nat.lt_of_le_of_lt b (z.1 i j p a)

theorem hullValid (u : Hull Q H) (l : ∀ i j, Q i j → i+j<n) : Valid n H := by
  constructor
  · intro i a
    by_cases z : H i=0
    · omega
    obtain ⟨x,y,p,b,c⟩ := (u i (H i-1)).mp (by omega)
    have := l x y p;omega
  intro i _
  by_cases z : H (i+1)=0
  · omega
  obtain ⟨x,y,p,b,c⟩ := (u (i+1) (H (i+1)-1)).mp (by omega)
  have := (u i (H (i+1)-1)).mpr ⟨x,y,p,by omega,c⟩
  omega

theorem familyCovers (u : Hull Q H) : Family s Q ↔ Covers s H := by
  constructor
  · intro h k _
    by_cases z : H k=0
    · omega
    obtain ⟨i,j,p,a,b⟩ := (u k (H k-1)).mp (by omega)
    have := atMost (h i j p) a;omega
  intro h i j p
  apply separation.mpr
  intro q x y c d a b e f
  have z := h x (by have := a.total;omega)
  have := (u x d).mpr ⟨i,j,p,by omega,by omega⟩
  have := minimum (q:=q) (k:=x) (a:=d) (s:=s) ⟨_,_,_,a,b,by omega⟩
  omega

theorem familyMin (u : Hull Q H) (h : Family s Q) :
    s.length+1+total H (s.length+1)≤size s :=
  optimalLower ((familyCovers u).mp h)

theorem familyExact (u : Hull Q H) (l : ∀ i j, Q i j → i+j<n) :
    (∃ s : List (Gate w), s.length=n ∧ Family s Q ∧ size s=n+1+total H (n+1)) ↔
    Fits w n H := by
  simp only [familyCovers u,←equivalent]
  exact jointOptimum (hullValid u l)

def Profile : List (Gate w) → (Nat → Nat) → Prop
  | [], _ => used ([] : List (Gate w))=1
  | g::s, F => used (g::s)=cnt (s.length+1) (fall F)+1 ∧ Profile s (back F)

theorem allLayers (v : Valid s.length H) (h : Covers s H)
    (cost : size s=s.length+1+total H (s.length+1)) : Profile s H := by
  induction s generalizing H with
  | nil => exact sizeEmpty
  | cons g s ih =>
    have z := (rigidity v h (by omega)).2
    have e := slope v
    rw [List.length_cons] at z e v
    rw [size,List.length_cons] at cost
    rw [Profile]
    exact ⟨z,ih v.prev (backward h) (by omega)⟩

theorem optimalProfile (u : Hull Q H) (l : ∀ i j, Q i j → i+j<s.length)
    (h : Family s Q) (cost : size s=s.length+1+total H (s.length+1)) : Profile s H :=
  allLayers (hullValid u l) ((familyCovers u).mp h) cost

#print axioms familyMin
#print axioms familyExact
#print axioms optimalProfile
#print axioms hullExists
end GridCost
