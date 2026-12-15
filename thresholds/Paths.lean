import Census
namespace GridCost
abbrev Gate (w : Nat) := Fin w → Bool → Fin w

variable {w : Nat} [NeZero w]

/-- The head gate is read last. The two counters record ones and zeros. -/
inductive Reach : List (Gate w) → Fin w → Nat → Nat → Prop
  | start : Reach [] 0 0 0
  | one {g : Gate w} {s q a b} : Reach s q a b → Reach (g::s) (g q true) (a+1) b
  | zero {g : Gate w} {s q a b} : Reach s q a b → Reach (g::s) (g q false) a (b+1)

variable {s t : List (Gate w)} {i j a b c d k : Nat} {q r : Fin w}
theorem Reach.total (p : Reach s q a b) : a+b=s.length := by
  induction p with
  | start => rfl
  | one _ ih | zero _ ih => rw [List.length_cons];omega

theorem edges (s : List (Gate w)) :
    (∃ q, Reach s q 0 s.length) ∧ (∃ r, Reach s r s.length 0) := by
  induction s with
  | nil => exact ⟨⟨_,.start⟩,⟨_,.start⟩⟩
  | cons g s ih =>
    obtain ⟨⟨q,u⟩,⟨r,v⟩⟩ := ih
    exact ⟨⟨_,.zero u⟩,⟨_,.one v⟩⟩

/-- In a given state one path has at most i ones and another at most j zeros. -/
def Cell (s : List (Gate w)) (i j : Nat) :=
  ∃ q a b c d, Reach s q a b ∧ Reach s q c d ∧ a≤i ∧ d≤j

variable {g : Gate w} {A B t : Nat}
theorem walk (s : List (Gate w)) (k : Nat) (h : k≤s.length) :
    ∃ q, Reach s q k (s.length-k) := by
  induction s generalizing k with
  | nil =>
    have : k=0 := by simpa using h
    subst k;exact ⟨_,.start⟩
  | cons g s ih =>
    rw [List.length_cons] at h ⊢
    cases k with
    | zero =>
      obtain ⟨_,p⟩ := ih 0 (by omega)
      exact ⟨_,.zero p⟩
    | succ k =>
      obtain ⟨_,p⟩ := ih k (by omega)
      rw [Nat.succ_sub_succ];exact ⟨_,.one p⟩

def Solves (s : List (Gate w)) (A B : Nat) :=
  ∃ decode : Fin w → Bool, ∀ q x y, Reach s q x y →
    (x+2≤A → decode q=false) ∧ (y+2≤B → decode q=true)

theorem separation : Solves s A B ↔
    ∀ q x y c d, Reach s q x y → Reach s q c d → x+2≤A → d+2≤B → False := by
  classical
  constructor
  · rintro ⟨f,h⟩ q x y c d l r u v
    have := (h _ _ _ l).1 u
    have := (h _ _ _ r).2 v
    simp_all
  intro h
  refine ⟨fun q => decide (∃ c d, Reach s q c d ∧ d+2≤B), ?_⟩
  intro q x y p
  constructor
  · intro u
    apply decide_eq_false
    rintro ⟨c,d,r,v⟩
    exact h q _ _ _ _ p r u v
  intro v
  exact decide_eq_true ⟨_,_,p,v⟩

/-- A collision extends along every common suffix. -/
def Safe (s : List (Gate w)) (A B : Nat) :=
  ∀ q x y c d, Reach s q x y → Reach s q c d → x+2≤A → d+2≤B → c≤x+1

theorem safeLast (ok : Solves s A B) : Safe s A B :=
  fun q x y c d l r u v => False.elim ((separation.mp ok) q x y c d l r u v)

theorem safePrev (h : Safe (g::s) A B) (len : (g::s).length+2≤A+B) : Safe s A B := by
  intro q x y c d l r u v
  rw [List.length_cons] at len
  by_cases e : x+3≤A
  · have := h _ _ _ _ _ (.one l) (.one r) e v;omega
  by_cases f : d+3≤B
  · exact h _ _ _ _ _ (.zero l) (.zero r) u f
  have := r.total;omega

/-- The remaining useful prefix weights form [t-B, min(t,A)]. -/
def Edge (s : List (Gate w)) (A B k : Nat) :=
  s.length-B ≤ k ∧ k < min s.length A ∧
  ∃ q x y c d, Reach s q x y ∧ Reach s q c d ∧ x ≤ k ∧ k < c

theorem propagate (e : Edge s A B k) (z : Nat) (bit : z≤1)
    (l : s.length+1-B≤k+z) (r : k+z<min (s.length+1) A) :
    Edge (g::s) A B (k+z) := by
  obtain ⟨_,_,q,x,y,c,d,h,f,u,v⟩ := e
  refine ⟨l,r,?_⟩
  cases z with
  | zero => exact ⟨_,_,_,_,_,.zero h,.zero f,u,v⟩
  | succ z => exact ⟨_,_,_,_,_,.one h,.one f,by omega,by omega⟩

end GridCost
