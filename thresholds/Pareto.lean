import Round
namespace GridCost
variable {n k i j w : Nat} {H F : Nat → Nat}
variable [NeZero w] {s : List (Gate w)} {g : Gate w}
variable {b : Nat} {Q : Nat → Nat → Prop}

/-- At a layer we may raise heights by coalescing consecutive constant runs.
    The cost is the resulting number of runs. Recurse on their predecessor. -/
def Plan (w : Nat) : Nat → (Nat → Nat) → Nat → Prop
  | 0, _, b => 1≤b
  | n+1, H, b => ∃ F c, Coarse (n+1) H F ∧ cnt (n+1) (fall F)+1≤w ∧
      c+(cnt (n+1) (fall F)+1)≤b ∧ Plan w n (back F) c

theorem validZ (s : List (Gate w)) : Valid s.length (floorZ s) := by
  constructor
  · intro i a
    obtain ⟨q,p⟩ := walk s i a
    have := minimum (s:=s) (q:=q) (k:=i) (a:=s.length-i) ⟨_,_,_,p,p,Nat.le_refl _⟩
    omega
  exact fun i _ => decreases s (Nat.le_succ _)

theorem planOf (v : Valid s.length H) (h : Covers s H) (c : size s≤b) :
    Plan w s.length H b := by
  induction s generalizing H b with
  | nil => rw [sizeEmpty] at c;exact c
  | cons g s ih =>
    have good := validZ (g::s)
    have p : Below (g::s).length H (floorZ (g::s)) := h
    let F := grouped (g::s).length H (floorZ (g::s))
    have coarse : Coarse (g::s).length H F := groupCoarse v good p
    have cov : Covers (g::s) F := (tighten v good p).2
    have cap : cnt (g::s).length (fall F)+1≤used (g::s) :=
      Nat.le_trans (Nat.add_le_add_right (groupCount v good p) 1) (stops _)
    have := capUsed (g::s)
    rw [List.length_cons,Plan]
    refine ⟨F,size s,coarse,?_,?_,ih coarse.valid.prev (backward cov) (Nat.le_refl _)⟩
    · exact Nat.le_trans cap this
    rw [size] at c;exact Nat.le_trans (Nat.add_le_add_left cap _) c

theorem relay (v : Below n (back H) F) (room : cnt (n+1) (fall H)+1≤w) (q : Fin w) (b : Bool) :
    ∃ r : Fin w, ∀ x y, x≤n → Record F q x y →
      Record H r (x+val b) (y+val (!b)) := by
  by_cases act : ∃ i, headAt F i ∧ cnt i (headAt F)=q.val ∧ i≤n
  · obtain ⟨i,p,l,u⟩ := act
    obtain ⟨j,d,e,f⟩ := representative H (i+val b)
    have vb : val b≤1 := by cases b <;> decide
    have t := rankLt d (by omega : j<n+1+1)
    rw [headCount] at t
    refine ⟨⟨cnt j (headAt H),by omega⟩,?_⟩
    rintro x y _ ⟨k,m,r,a,z⟩
    have := nameUnique m p (r.trans l.symm)
    subst k
    refine ⟨_,d,rfl,by omega,?_⟩
    have z' := v i u
    unfold back at z'
    cases b <;> simp [val] at f ⊢ <;> omega
  refine ⟨0,?_⟩
  rintro x y z ⟨k,m,r,a,_⟩
  exact (act ⟨_,m,r,by omega⟩).elim


theorem realize (v : Valid n H) (p : Plan w n H b) :
    ∃ (s : List (Gate w)) (F : Nat → Nat), s.length=n ∧ size s≤b ∧
      Valid n F ∧ Below n H F ∧ Sound s F := by
  induction n generalizing H b with
  | zero =>
    rw [Plan] at p
    refine ⟨[],H,rfl,by rw [sizeEmpty];exact p,v,fun _ _ => Nat.le_refl _,?_⟩
    intro q x y r;cases r
    exact ⟨0,.inl rfl,rfl,by omega,by rw [v.zero];omega⟩
  | succ n ih =>
    rw [Plan] at p
    obtain ⟨F,c,r,room,cost,next⟩ := p
    obtain ⟨s,G,l,d,_,u,h⟩ := ih r.valid.prev next
    let g : Gate w := fun q z => Classical.choose (relay u room q z)
    have good : Sound (g::s) F := by
      intro q x y z
      cases z with
      | one f =>
        have := f.total
        exact Classical.choose_spec (relay u room _ true) _ _ (by omega) (h _ _ _ f)
      | zero f =>
        have := f.total
        exact Classical.choose_spec (relay u room _ false) _ _ (by omega) (h _ _ _ f)
    have z := lastBound good
    rw [List.length_cons,l] at z
    refine ⟨g::s,F,by simp [l],?_,r.valid,r.covers,good⟩
    rw [size];omega

/-- Exact decision recurrence for arbitrary feasible query families and
    simultaneous bounds on maximum width and total reachable states. -/
theorem pareto (u : Hull Q H) (l : ∀ i j, Q i j → i+j<n) :
    (∃ s : List (Gate w), s.length=n ∧ Family s Q ∧ size s≤b) ↔ Plan w n H b := by
  have v := hullValid u l
  constructor
  · rintro ⟨s,e,h,c⟩
    subst n
    exact planOf v ((familyCovers u).mp h) c
  intro p
  obtain ⟨s,F,e,c,d,f,h⟩ := realize v p
  subst n
  exact ⟨s,rfl,(familyCovers u).mpr (fun k m => Nat.le_trans (f k m) (correct d h k m)),c⟩

#print axioms planOf
#print axioms realize
#print axioms pareto
end GridCost
