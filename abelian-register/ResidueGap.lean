import ProfileCompact
namespace RegisterLimit.Readout.Cut
open RegisterLimit.Weighted RegisterLimit.Binary
variable {s t u v : List Row} {f g : Row} {x y a d z M w r : Int} {b c : Bool}
variable {n m k i j Q : Nat}
/-- A group of diameter ≤49 misses some residue mod 51. -/
theorem missingResidue (f : Row) (g : Nat → Nat) (q s : Nat) (hs : s≤255) (hq : g s=q)
    (pay : ∀ i j, i≤255 → j≤255 → g i=g j → (i:Int)-51*f.m i-((j:Int)-51*f.m j)≤49) :
    ∃ r, r≤50 ∧ ∀ i, i≤255 → i%51=r → g i≠q := by
  obtain ⟨j,hj,hq',hmin⟩ :=
    extreme (fun i => g i=q) (fun i => (i:Int)-51*f.m i) hs hq
  refine ⟨(((j:Int)-1)%51).toNat,by omega,?_⟩
  intro i u v t
  have := hmin i u t
  have := pay i j u hj (t.trans hq'.symm)
  omega

theorem residueGap (f : Row) (g l : Nat → Nat) (hg : ∀ i, i≤255 → g i<4)
    (hl : ∀ i, i≤255 → l i<6)
    (eq : ∀ i j, i≤255 → j≤255 → l i=l j → g i=g j ∧ f.m i=f.m j)
    (pay : ∀ i j, i≤255 → j≤255 → g i=g j →
      (i:Int)-51*f.m i-((j:Int)-51*f.m j)≤49) : False := by
  -- equal labels: same g, same m, positions within 49
  have key : ∀ x y, x≤255 → y≤255 → l x=l y →
      g x=g y ∧ (x:Int)-y≤49 ∧ (y:Int)-x≤49 := by
    intro x y hx hy h
    obtain ⟨u,v⟩ := eq x y hx hy h
    have s := pay x y hx hy u
    have t := pay y x hy hx u.symm
    exact ⟨u, by omega, by omega⟩
  -- five anchors, at most four g-values
  have two : ∃ a b, a<5 ∧ b<5 ∧ a≠b ∧ g (51*a)=g (51*b) := by
    apply Classical.byContradiction
    intro h
    have := lineCount (m:=5) (n:=4) (fun a => g (51*a)) (fun a ha => hg _ (by omega))
      (fun a b ha hb e => Classical.byContradiction fun ne => h ⟨a,b,ha,hb,ne,e⟩)
    omega
  obtain ⟨a,b,ha,hb,hab,hgab⟩ := two
  obtain ⟨r,hr,miss⟩ := missingResidue f g (g (51*a)) (51*a) (by omega) rfl pay
  -- seven positions: r+51k (k<5), 51a, 51b
  obtain ⟨p,p1,p2,p3⟩ : ∃ p : Nat → Nat,
      (∀ k, k<5 → p k=r+51*k) ∧ p 5=51*a ∧ p 6=51*b :=
    ⟨fun k => if k<5 then r+51*k else if k=5 then 51*a else 51*b,
      fun k hk => if_pos hk, by simp, by simp⟩
  have cl : ∀ k, k<7 → (k<5 ∧ p k=r+51*k ∧ g (p k)≠g (51*a)) ∨
      (k=5 ∧ p k=51*a ∧ g (p k)=g (51*a)) ∨ (k=6 ∧ p k=51*b ∧ g (p k)=g (51*a)) := by
    intro k hk
    rcases (by omega : k<5 ∨ k=5 ∨ k=6) with h | h | h
    · exact Or.inl ⟨h, p1 k h, by rw [p1 k h]; exact miss _ (by omega) (by omega)⟩
    · subst h; exact Or.inr (Or.inl ⟨rfl, p2, by rw [p2]⟩)
    · subst h; exact Or.inr (Or.inr ⟨rfl, p3, by rw [p3]; exact hgab.symm⟩)
  have bd : ∀ k, k<7 → p k≤255 := fun k hk => by have := cl k hk; omega
  have inj : ∀ k k', k<7 → k'<7 → l (p k)=l (p k') → k=k' := by
    intro k k' hk hk' e
    obtain ⟨g1,n1,n2⟩ := key (p k) (p k') (bd k hk) (bd k' hk') e
    have c1 := cl k hk
    have c2 := cl k' hk'
    omega
  have := lineCount (m:=7) (n:=6) (fun k => l (p k)) (fun k hk => hl _ (bd k hk))
    (fun k k' hk hk' e => inj k k' hk hk' e)
  omega

#print axioms residueGap
end RegisterLimit.Readout.Cut
