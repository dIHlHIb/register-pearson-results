import Paths
namespace GridCost
variable {w : Nat}
variable {A B t i j k a b u v : Nat}
variable {E : Nat → Nat → Prop}

structure Diagram (w A B : Nat) (E : Nat → Nat → Prop) : Prop where
  edge : ∀ t i, E t i → t-B≤i ∧ i<min t A
  step : ∀ t i z, E t i → z≤1 → t+1-B≤i+z → i+z<min (t+1) A → E (t+1) (i+z)
  fits : ∀ t, t≤A+B → cnt (t+1) (kept (t-B) (min t A) (E t)) ≤ w

def clamp (A B t x : Nat) := max (t-B) (min A x)
def Carries (A B : Nat) (E : Nat → Nat → Prop) (t i x : Nat) :=
  clamp A B t x = i ∨ (E t i ∧ clamp A B t x = i+1)

def live (A B : Nat) (E : Nat → Nat → Prop) (t : Nat) :=
  kept (t-B) (min t A) (E t)

theorem route (h : Diagram w A B E) (l : live A B E t i) (u : t+1≤A+B) (z : Nat) (bit : z≤1) :
    ∃ j, live A B E (t+1) j ∧
      ∀ x, x≤t → Carries A B E t i x → Carries A B E (t+1) j (x+z) := by
  obtain ⟨left,right,_⟩ := l
  let y := clamp A B (t+1) (i+z)
  have yl : t+1-B≤y := by unfold y clamp;omega
  have yr : y≤min (t+1) A := by unfold y clamp;omega
  have next (x) (a : x≤t) (p : Carries A B E t i x) :
      Carries A B E (t+1) y (x+z) := by
    rcases p with eq|⟨e,eq⟩
    · left;unfold y clamp at *;omega
    by_cases same : clamp A B (t+1) (x+z)=y
    · exact .inl same
    have ex := h.edge _ _ e
    have r : y=i+z := by unfold y clamp at *;omega
    right
    rw [r]
    have hi : i+z<min (t+1) A := by unfold y clamp at *;omega
    exact ⟨h.step t i z e bit (by omega) hi,by unfold y clamp at *;omega⟩
  by_cases drop : 0<y ∧ ends (E (t+1)) (y-1)
  · obtain ⟨pos,p,no⟩ := drop
    rw [show y-1+1=y by omega] at no
    have b := h.edge _ _ p
    refine ⟨y-1, ⟨b.1, by omega, ?_⟩, ?_⟩
    · rintro ⟨g,_,m⟩
      rw [show y-1-1+1=y-1 by omega] at m
      exact m p
    intro x a e
    rcases next x a e with eq|⟨f,_⟩
    · exact .inr ⟨p,by omega⟩
    exact (no f).elim
  exact ⟨y,⟨yl,yr,drop⟩,next⟩

noncomputable def code (A B : Nat) (E : Nat → Nat → Prop) (t i : Nat) : Nat :=
  cnt i (live A B E t)

theorem codeInj (p : live A B E t i) (q : live A B E t j)
    (e : code A B E t i=code A B E t j) : i=j := by
  unfold code at e
  rcases Nat.lt_trichotomy i j with a|a|a
  · have := rankLt p a;omega
  · exact a
  have := rankLt q a;omega

theorem codeLt (h : Diagram w A B E) (u : t≤A+B) (p : live A B E t i) :
    code A B E t i < w := by
  have := p.2.1
  exact Nat.lt_of_lt_of_le (rankLt p (by omega : i<t+1)) (h.fits t u)

#print axioms route

end GridCost
