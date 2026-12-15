import ReadMask
namespace Slope.Grid
open UniqueSum UniqueSum.Group RegisterLower Counting
variable {G : Type} [Group G] {d : G} {e : Code G} {dec : G → Nat}
  {n i j x y k m h r D : Nat}
variable {b : Mask} {f : Nat → G}

theorem labelsEqual (gen : Generates d) (size : 8<elems (G:=G).length)
    (u : x≤8) (v : y≤8) (z : G) (eq : mul d x+z=mul d y+z) : x=y := by
  have h := cancelR _ _ _ eq
  exact Nat.le_antisymm (Nat.le_of_not_gt fun p => generatesDistinct gen _ _ p (by omega) h.symm)
    (Nat.le_of_not_gt fun p => generatesDistinct gen _ _ p (by omega) h)

omit [Group G] in
theorem topThree (a : LocalBits b f) (diff : ∀ x, 53≤x → x≤255 → f 21≠f x) :
    3≤costBits b := by
  apply three
  intro j le lt
  rcases (by omega : j=5 ∨ j=6 ∨ j=7) with rfl|rfl|rfl <;>
    exact mustRead (x:=21) a (by decide) (diff _ (by decide) (by decide))

theorem phaseThree (a : LocalBits b f) (gen : Generates d) (size : 8<elems (G:=G).length)
    (small : h≤31) (p : ∀ x, x≤255 → f x=mul d ((x+h)/32)+f 0) : 3≤costBits b := by
  apply topThree a
  intro x lo hi eq
  rw [p 21 (by decide),p x hi] at eq
  have := labelsEqual gen size (by omega) (by omega) _ eq
  omega

theorem crossThree (a : LocalBits b f) (gen : Generates d) (size : 8<elems (G:=G).length)
    (lo : 28≤r) (hi : r≤30) (p : CrossRow d r f m) : 3≤costBits b := by
  obtain ⟨h,q,o,e⟩ := p
  apply topThree a
  intro x u v eq
  obtain ⟨a1,b1,c1,e1⟩ := e 21 (by decide)
  obtain ⟨a2,b2,c2,e2⟩ := e x v
  have := labelsEqual gen size (x:=q 21) (y:=q x) (by omega) (by omega) _ (e1.symm.trans (eq.trans e2))
  rcases rates lo hi with rfl|rfl|rfl <;> rcases o with o|o <;> omega

/-- A short certificate for the two possible high-resolution shapes.
The witness x uses a pair differing only at j. -/
def pairCert (a c w h j x : Nat) :=
  edge x j ∧ c*((a*x+h)/c)+w<a*(x+2^j)+h

instance (a c w h j x : Nat) : Decidable (pairCert a c w h j x) := by
  unfold pairCert; infer_instance

def firstInput (h j : Nat) :=
  [[28,28,25,21,13],[56,56,24,20,12],[26,25,24,19,11],
   [54,24,24,18,10],[24,24,24,17,9],[52,52,49,16,8]][h]!.getD j 0

def otherInput (h j : Nat) :=
  if j<2 then 28*(h+1) else if j<5 then 29-2^j-h/2 else 0

set_option maxRecDepth 8192 in
theorem cert29 : ∀ h : Fin 6, ∀ j : Fin 8,
    pairCert 1 29 28 h j (firstInput h j) := by decide

set_option maxRecDepth 8192 in
theorem cert57 : ∀ h : Fin 4, ∀ j : Fin 8,
    pairCert 2 57 57 h j (otherInput h j) := by decide


theorem demands {α β w : Nat} {q : Nat → Nat}
    (a : LocalBits b f) (gen : Generates d) (size : 8<elems (G:=G).length) (pos : 0<β)
    (pairs : ∀ j : Fin 8, ∃ x, pairCert α β w h j x)
    (lab : ∀ x, x≤255 → q x≤8 ∧ β*q x≤α*x+h ∧ α*x+h≤β*q x+w ∧
      f x=mul d (q x)+f 0) : 8≤costBits b := by
  have all (j : Nat) (hj : j<8) : b j=true := by
    obtain ⟨x,p,c⟩ := pairs ⟨j,hj⟩
    change edge x j at p
    have fit := p.1
    obtain ⟨u,l,_,s⟩ := lab x (Nat.le_trans (Nat.le_add_right _ _) fit)
    obtain ⟨v,_,r,t⟩ := lab (x+2^j) fit
    apply mustRead a p
    intro eq
    have m := labelsEqual gen size u v _ (s.symm.trans (eq.trans t))
    rw [←m] at r
    have le := Nat.mul_le_mul_left β ((Nat.le_div_iff_mul_le pos).mpr
      (by rw [Nat.mul_comm]; exact l : q x*β≤α*x+h))
    change β*((α*x+h)/β)+w<α*(x+2^j)+h at c
    omega
  have bound := Counting.mono 8 (fun _ => 1) (fun j => (b j).toNat)
    (by intro j hj; dsimp only; rw [all j hj]; exact Nat.le_refl _)
  rw [Counting.const] at bound
  exact bound

theorem highEight (a : LocalBits b f) (gen : Generates d) (size : 8<elems (G:=G).length)
    (p : Window d f 8) : 8≤costBits b := by
  obtain ⟨h,q,o,row⟩ := p
  apply demands (α:=1) (β:=29) (w:=28) (h:=h) (q:=q) a gen size (by decide)
    (fun j => ⟨_,cert29 ⟨h,by omega⟩ j⟩)
  intro x hx
  obtain ⟨u,v,w,z⟩ := row x hx
  exact ⟨u,by omega,by omega,z⟩

theorem halfEight (a : LocalBits b f) (gen : Generates d) (size : 8<elems (G:=G).length)
    (small : k≤1) (p : HalfTable d f k) : 8≤costBits b := by
  obtain ⟨q,row,dist⟩ := p
  let bound (h : Nat) := ∀ x, x≤255 → 57*q x≤2*x+h
  have init : bound 3 := by
    intro x hx
    have := dist 255 x (by decide) hx
    have := (row 255 (by decide)).1
    omega
  obtain ⟨h,lo,leastH⟩ := least bound 3 init
  have sm := leastH _ init
  apply demands (α:=2) (β:=57) (w:=57) (h:=h) (q:=q) a gen size (by decide)
    (fun j => ⟨_,cert57 ⟨h,by omega⟩ j⟩)
  intro x hx
  refine ⟨(row x hx).1,lo x hx,?_,(row x hx).2⟩
  have first := lo 0 (by decide)
  have := dist x 0 hx (by decide)
  apply Nat.le_of_not_gt
  intro gt
  have better : bound (h-1) := by
    intro y hy
    have := dist x y hx hy
    omega
  have := leastH _ better
  omega

#print axioms highEight
#print axioms halfEight

end Slope.Grid
