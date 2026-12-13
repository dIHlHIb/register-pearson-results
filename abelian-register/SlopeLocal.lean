import Slope
namespace Slope
open UniqueSum UniqueSum.Group
variable {N : Nat} {G : Type} [Group G]

def delta (x y : G) := x + -y

theorem delta_spec (x y : G) : delta x y + y=x := by
  rw [delta,add_assoc,neg_add,RegisterLower.rightZero]

theorem cancelR (x y z : G) (h : x+z=y+z) : x=y :=
  RegisterLower.cancel z x y (by rw [add_comm z x,add_comm z y]; exact h)

theorem delta_eq (x y z : G) : delta x y=z ↔ x=z+y := by
  constructor
  · intro h; rw [←h,delta_spec]
  · intro h; exact cancelR _ _ y ((delta_spec _ _).trans h)

def imageN (v : Nat → G) (n : Nat) (x : G) := ∃ i, i<n ∧ x=v i

theorem imageLower (v : Nat → G) (n : Nat)
    (distinct : ∀ i j, i<j → j<n → v i≠v j) : n≤card (imageN v n) := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have low := ih (fun i j ij jn => distinct i j ij (by omega))
    have sub (x) : imageN v n x → imageN v (n+1) x := by
      rintro ⟨i,hi,rfl⟩; exact ⟨i,by omega,rfl⟩
    have ht := inc (g:=v n) sub (by
      rintro ⟨i,hi,eq⟩
      exact distinct i n hi (by omega) eq.symm) ⟨n,by omega,rfl⟩
    omega

theorem imageExhaust (v : Nat → G) (n : Nat) (P : G → Prop)
    (distinct : ∀ i j, i<j → j<n → v i≠v j)
    (inside : ∀ i, i<n → P (v i)) (budget : card P≤n) :
    ∀ x, P x → imageN v n x := by
  intro x hx
  apply Classical.byContradiction
  intro no
  have sub (x) : imageN v n x → P x := by rintro ⟨i,hi,rfl⟩; exact inside i hi
  have := inc sub no hx
  have := imageLower v n distinct
  omega

theorem cardB (a : RowN N G) : card (B a)=q a+1 := by
  have := positive (A:=B a) (Or.inl rfl)
  unfold q
  omega

private theorem prefixBound (a : RowN N G) (p : Nat → Nat) (n : Nat)
    (last : ∀ i, i<n → p i+a.r<N)
    (diff : ∀ i j, i<j → j<n → a.f (p i)≠a.f (p j)) : n≤q a := by
  let v := fun i => delta (a.f N) (a.base+a.f (p i))
  have nonzero (i) (hi : i<n) : v i≠0 := by
    intro zero
    have eq := (delta_eq _ _ _).mp zero
    rw [zero_add] at eq
    exact a.peak _ _ (by omega) (last i hi) eq
  have distinct (i j) (ij : i<j) (jn : j<n) : v i≠v j := by
    intro eq
    have h1 := delta_spec (a.f N) (a.base+a.f (p i))
    have h2 := delta_spec (a.f N) (a.base+a.f (p j))
    change v i+_= _ at h1
    change v j+_= _ at h2
    rw [eq] at h1
    exact diff i j ij jn (RegisterLower.cancel _ _ _ (RegisterLower.cancel _ _ _ (h1.trans h2.symm)))
  have sub (x) : imageN v n x → B a x := by
    rintro ⟨i,hi,rfl⟩
    have step := last i hi
    exact Or.inr ⟨N,p i,⟨by omega,by omega,(delta_spec _ _).symm⟩,step⟩
  have h := inc (g:=(0:G)) sub (by rintro ⟨i,hi,e⟩; exact nonzero i hi e.symm) (Or.inl rfl)
  have := imageLower v n distinct
  rw [cardB] at h
  omega

private theorem spaced (s i j : Nat) (h : i<j) : i*s+s≤j*s := by
  simpa [Nat.add_mul] using Nat.mul_le_mul_right s h

theorem basicLevels (a : RowN N G) : N/(a.r+1)≤q a := by
  let s := a.r+1
  have fit := Nat.div_mul_le_self N s
  apply prefixBound a (fun i => i*s)
  · intro i hi
    have h := spaced s i (N/s) hi
    dsimp [s] at *
    omega
  · intro i j ij jn eq
    have below := spaced s j (N/s) jn
    have gap := spaced s i j ij
    dsimp [s] at *
    exact a.sep _ _ (by omega) (by omega) eq.symm

private theorem priceTable : ∀ r : Fin 256, 52≤r.val+3*(255/(r.val+1)) := by
  set_option maxRecDepth 8192 in decide

private theorem tightTable : ∀ r : Fin 256, r.val+3*(255/(r.val+1))≤52 →
    r.val=31 ∨ r.val=28 ∨ r.val=25 := by
  set_option maxRecDepth 8192 in decide

theorem localPrice (a : Row G) : 52≤a.r+3*q a := by
  have := basicLevels a
  have := priceTable ⟨a.r,by have := a.fit; have := a.len; omega⟩
  simp only at this
  omega

theorem tightTypes {a : Row G} (h : Tight a) :
    (a.r=31 ∧ q a=7) ∨ (a.r=28 ∧ q a=8) ∨ (a.r=25 ∧ q a=9) := by
  have := basicLevels a
  unfold Tight at h
  have t := tightTable ⟨a.r,by have := a.fit; have := a.len; omega⟩ (by dsimp; omega)
  dsimp at t
  omega

theorem tightBase {a : Row G} (h : Tight a) : a.base=0 := by
  apply Classical.byContradiction
  intro ne
  have cases := tightTypes h
  have bound : q a+1≤q a := by
    apply prefixBound a (fun i => i*a.r)
    · intro i hi
      rcases cases with ⟨r,z⟩|⟨r,z⟩|⟨r,z⟩ <;> simp only [r,z] at hi ⊢ <;> omega
    · intro i j ij jn eq
      have sep := spaced a.r i j ij
      apply a.strong ne (j*a.r) (i*a.r) _ sep eq.symm
      rcases cases with ⟨r,z⟩|⟨r,z⟩|⟨r,z⟩ <;> simp only [r,z] at jn ⊢ <;> omega
  omega

/-- Saturated sample count and zero base are enough to recover the row
progression, independently of whether the supporting-price bound is tight. -/
def Regular (a : RowN N G) := a.base=0 ∧ q a=N/(a.r+1) ∧ 2≤q a

theorem tightRegular {a : Row G} (h : Tight a) : Regular a := by
  refine ⟨tightBase h, ?_⟩
  rcases tightTypes h with ⟨r,z⟩|⟨r,z⟩|⟨r,z⟩ <;> rw [r,z] <;> decide

def sample (a : RowN N G) (i : Nat) := delta (a.f (i*(a.r+1))) (a.f 0)

theorem sampleZero (a : RowN N G) : sample a 0=0 := by
  apply (delta_eq _ _ _).mpr
  simp [zero_add]

theorem sampleFit {a : RowN N G} (h : Regular a) {j : Nat} (hj : j≤q a) : j*(a.r+1)≤N := by
  rw [h.2.1] at hj
  exact Nat.le_trans (Nat.mul_le_mul_right (a.r+1) hj) (Nat.div_mul_le_self _ _)

theorem forward {a : RowN N G} (h : Regular a) {i j : Nat} (ij : i<j) (hj : j≤q a) :
    B a (delta (sample a j) (sample a i)) ∧ sample a i≠sample a j := by
  have bounds := sampleFit h hj
  have gap := spaced (a.r+1) i j ij
  have e (k : Nat) : sample a k+a.f 0=a.f (k*(a.r+1)) := delta_spec _ _
  have step : a.f (j*(a.r+1))=delta (sample a j) (sample a i)+(a.base+a.f (i*(a.r+1))) := by
    rw [h.1,zero_add,←e i,←add_assoc,delta_spec,e]
  refine ⟨Or.inr ⟨_,_,⟨bounds,by omega,step⟩,by omega⟩,?_⟩
  intro same
  exact a.sep (j*(a.r+1)) (i*(a.r+1)) bounds (by omega) (by rw [←e i,←e j,same])

theorem sampleMem {a : RowN N G} (h : Regular a) {j : Nat} (hj : j≤q a) : B a (sample a j) := by
  by_cases z : j=0
  · exact Or.inl (by rw [z,sampleZero])
  · have e : delta (sample a j) (sample a 0)=sample a j :=
      (delta_eq _ _ _).mpr (by rw [sampleZero,RegisterLower.rightZero])
    exact e ▸ (forward h (by omega : 0<j) hj).1

theorem sampleCover {a : RowN N G} (h : Regular a) {x : G} (hx : B a x) :
    ∃ i, i≤q a ∧ x=sample a i := by
  obtain ⟨i,hi,rfl⟩ := imageExhaust (sample a) (q a+1) (B a)
    (fun _ _ ij hj => (forward h ij (by omega)).2)
    (fun _ hj => sampleMem h (by omega)) (Nat.le_of_eq (cardB a)) x hx
  exact ⟨i,by omega,rfl⟩

#print axioms localPrice
#print axioms tightTypes
#print axioms tightRegular
#print axioms sampleCover
end Slope
