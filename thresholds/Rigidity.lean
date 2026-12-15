import Boundary
import AnyGap
namespace GridCost
variable {n k i j w : Nat} {H F : Nat → Nat}
variable [NeZero w] {s : List (Gate w)} {g : Gate w}

def Answers (s : List (Gate w)) (H : Nat → Nat) :=
  ∀ i, i≤s.length → H i>0 → Solves s (i+2) (H i+1)

def Covers (s : List (Gate w)) (H : Nat → Nat) :=
  ∀ k, k≤s.length → H k≤floorZ s k

theorem equivalent : Answers s H ↔ Covers s H := by
  constructor
  · intro h i u
    by_cases e : 0<H i
    · have z := h i u e
      rw [show H i+1=H i-1+2 by omega] at z
      have := atMost z (Nat.le_refl _);omega
    omega
  intro h i l _
  apply separation.mpr
  intro q x y c d p r u v
  have := minimum (q:=q) (s:=s) (k:=i) (a:=d) ⟨_,_,_,p,r,by omega⟩
  have := h i l;omega

theorem backward (h : Covers (g::s) H) : Covers s (back H) := by
  intro i l
  have := child g s i
  have := h i (by rw [List.length_cons];omega)
  have := h (i+1) (by rw [List.length_cons];omega)
  unfold back;omega

theorem compare (h : Covers s H) (l : n≤s.length+1) :
    total H n ≤ total (floorZ s) n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    specialize ih (by omega)
    have := h n (by omega)
    rw [total,total];omega

theorem optimalLower (h : Covers s H) :
    s.length+1+total H (s.length+1) ≤ size s := by
  have := compare h (Nat.le_refl _)
  have := envelope s;omega

theorem rigid (h : Covers s H) (cost : size s≤s.length+1+total H (s.length+1)) :
    ∀ k, k≤s.length → H k=floorZ s k := by
  have sharp (n) (l : n≤s.length+1) (e : total (floorZ s) n ≤ total H n) :
      ∀ k, k<n → H k=floorZ s k := by
    induction n with
    | zero => intro k u;omega
    | succ n ih =>
      rw [total,total] at e
      have := h n (by omega)
      have := compare h (by omega : n≤s.length+1)
      intro k u
      by_cases z : k=n
      · subst k;omega
      exact ih (by omega) (by omega) _ (by omega)
  have := envelope s
  intro k u
  exact sharp (s.length+1) (by omega) (by omega) _ (by omega)

theorem forced (h : Covers s H) (cost : size s≤s.length+1+total H (s.length+1)) :
    cnt s.length (fall H)+1≤used s := by
  have eq := rigid h cost
  have b : cnt s.length (fall H) ≤ cnt s.length (Drop s) := by
    apply sumLE
    intro k l e
    unfold Drop;rw [←eq (k+1) (by omega),←eq k (by omega)];exact e
  have := stops s;omega

theorem rigidity (v : Valid s.length H) (h : Covers s H)
    (cost : size s≤s.length+1+total H (s.length+1)) :
    Fits w s.length H ∧ used s=cnt s.length (fall H)+1 := by
  induction s generalizing H with
  | nil =>
    rw [sizeEmpty] at cost
    have : used ([] : List (Gate w))=1 := sizeEmpty
    rw [this];exact ⟨True.intro,rfl⟩
  | cons g s ih =>
    have f := forced h cost
    have e := slope v
    rw [List.length_cons] at v f e ⊢
    rw [size,List.length_cons] at cost
    have low := optimalLower (backward h)
    have b := ih v.prev (backward h) (by omega)
    have cap : used (g::s) ≤ w := by
      apply embed id
      · exact fun _ a _ => a
      exact fun _ _ _ _ _ _ z => z
    rw [Fits]
    exact ⟨⟨by omega,b.1⟩,by omega⟩

#print axioms rigidity
end GridCost
