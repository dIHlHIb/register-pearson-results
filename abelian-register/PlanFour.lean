import PlanPieces
namespace RegisterLimit
variable {N t E h k c j r n : Nat} {x y z : Int} {s : List Int}

def below (N c : Nat) := max 1 ((N+1)/(c+1))
def above (N c : Nat) := N/(c+1)+1

theorem belowBounds (N c : Nat) : 1≤below N c ∧ below N c≤N+1 := by
  have := Nat.div_le_self (N+1) (c+1)
  unfold below;omega

theorem aboveBounds (N c : Nat) : 1≤above N c ∧ above N c≤N+1 := by
  have := Nat.div_le_self N (c+1)
  exact ⟨Nat.succ_pos _,Nat.succ_le_succ this⟩

theorem aboveFit (N c : Nat) : N+1≤above N c*(c+1) := by
  by_cases e : above N c*(c+1)≤N
  · have := (Nat.le_div_iff_mul_le (by omega : 0<c+1)).mpr e
    unfold above at this;omega
  omega

theorem aboveLe (h : Nat) (d : N+1≤h*(c+1)) : above N c≤h := by
  by_cases e : h≤N/(c+1)
  · have := (Nat.le_div_iff_mul_le (by omega : 0<c+1)).mp e
    omega
  unfold above;omega

theorem belowFit (hp : 1≤h) (d : h*(c+1)≤N+1) :
    h≤below N c ∧ below N c*(c+1)≤N+1 := by
  have e := (Nat.le_div_iff_mul_le (by omega : 0<c+1)).mpr d
  unfold below;rw [Nat.max_eq_right (by omega)]
  exact ⟨e,Nat.div_mul_le_self _ _⟩

def four (N t c r : Nat) :=
  min (min (mix N t c r (below N (c+1))) (mix N t c r (above N c)))
      (min (mix N t c r (above N (c+1))) (mix N t c r (below N c)))

theorem fourLow (hp : 1≤h) (N t c r : Nat) : four N t c r≤mix N t c r h := by
  unfold four
  by_cases d : h*(c+2)≤N+1
  · obtain ⟨lb,hit⟩ := belowFit (c:=c+1) hp d
    have := mixLeft (c:=c) lb hit t r
    omega
  by_cases e : N+1≤h*(c+1)
  · have := mixRight (aboveLe h e) (aboveFit N c) t r
    omega
  obtain ⟨lb,hit⟩ := belowFit hp (show h*(c+1)≤N+1 by omega)
  have v := aboveLe (N:=N) (c:=c+1) h (show N+1≤h*(c+2) by omega)
  have := middleMin v lb hit (aboveFit N (c+1)) t r
  omega

theorem fourPlan (eq : E=t*c+r) (le : r≤t) (N : Nat) : Plan N t E (four N t c r) := by
  have u := balancedPlan eq le (belowBounds N (c+1)).1 (belowBounds N (c+1)).2
  have v := balancedPlan eq le (aboveBounds N c).1 (aboveBounds N c).2
  have w := balancedPlan eq le (aboveBounds N (c+1)).1 (aboveBounds N (c+1)).2
  have z := balancedPlan eq le (belowBounds N c).1 (belowBounds N c).2
  have p {x y : Int} (l : Plan N t E x) (m : Plan N t E y) : Plan N t E (min x y) := by
    by_cases e : x≤y
    · rw [Int.min_eq_left e]; exact l
    rw [Int.min_eq_right (by omega)];exact m
  exact p (p u v) (p w z)

/-- The prediction uses E for the converse and E-1 for achievability. -/
def frontier (N t E : Nat) : Int :=
  if t=0 then 0 else four N t (E/t) (E%t)

theorem frontierIff : Plan N t E z ↔ frontier N t E≤z := by
  unfold frontier
  by_cases e : t=0
  · subst t
    rw [if_pos rfl]
    constructor
    · rintro ⟨h,s,_,_,j,_,_,w⟩
      obtain rfl := List.eq_nil_of_length_eq_zero j
      simpa [cost] using w
    exact fun j => ⟨1,[],by omega,by omega,rfl,by simp,by simp,by simpa [cost]⟩
  rw [if_neg e]
  have hit := (Nat.div_add_mod E t).symm
  have le := Nat.le_of_lt (Nat.mod_lt E (show 0<t by omega))
  constructor
  · rintro ⟨h,s,hp,_,j,_,w,u⟩
    exact Int.le_trans (fourLow hp _ _ _ _) (Int.le_trans (balanceLow j w hit le _ _) u)
  exact fun h => (fourPlan hit le N).raise h
#print axioms frontierIff
end RegisterLimit
