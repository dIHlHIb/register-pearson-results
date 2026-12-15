import ReadLift
namespace RegisterLimit.Readout
variable {s t : List Row} {f : Row} {x y z w K U : Int} {b c : Bool}
variable {V : Bool → Int} {D : Nat}

def Price (U n M R : Int) :=
  (U=51 → 55*n≤R+M ∧ 255*n≤R+51*M) ∧
  (U=52 → 51*n≤R ∧ 243*n≤R+48*M)

def Range (f : Row) (M : Int) := ∀ i j, i≤255 → j≤255 → f.m i-f.m j≤M
def val (f : Row) (U : Int) (i : Nat) : Int := i-U*f.m i

theorem high (F : Nat → Int) (n : Nat) :
    ∃ i, i≤n ∧ ∀ j, j≤n → F j≤F i := by
  induction n with
  | zero => exact ⟨0,by omega,fun j h => by rw [show j=0 by omega];omega⟩
  | succ n ih =>
    obtain ⟨i,p,b⟩ := ih
    by_cases v : F i≤F (n+1)
    · refine ⟨n+1,by omega,?_⟩
      intro j h
      by_cases a : j=n+1
      · subst j;omega
      have := b j (by omega);omega
    refine ⟨i,by omega,?_⟩
    intro j h
    by_cases a : j=n+1
    · subst j;omega
    exact b j (by omega)

theorem whole (F : Nat → Int) :
    ∃ i j, i≤255 ∧ j≤255 ∧ ∀ a b, a≤255 → b≤255 → F a-F b≤F i-F j := by
  obtain ⟨i,l,p⟩ := high F 255
  obtain ⟨j,r,q⟩ := high (fun a => -F a) 255
  exact ⟨i,j,l,r,fun a b u v => by have := p a u;have := q b v;omega⟩

variable {R M : Int}
theorem rowPrice (r : Range f M)
    (cap : ∀ i j, i≤255 → j≤255 → val f U i-val f U j≤R) : Price U 1 M R := by
  have a := cap 255 0 (by decide) (by decide)
  have c := r 255 0 (by decide) (by decide)
  have slope (pos : 1≤U) (le : U≤256) : U-1≤R := by
    by_cases v : ∃ i, i<255 ∧ f.m i<f.m (i+1)
    · obtain ⟨i,s,t⟩ := v
      have h := cap i (i+1) (by omega) (by omega)
      have := Int.mul_le_mul_of_nonneg_left (show f.m i+1≤f.m (i+1) by omega)
        (show 0≤U by omega)
      rw [Int.mul_add,Int.mul_one] at this
      unfold val at h;omega
    have down (i : Nat) (e : i≤255) : f.m i≤f.m 0 := by
      induction i with
      | zero => omega
      | succ i ih =>
        have := ih (by omega)
        have : f.m (i+1)≤f.m i := Int.le_of_not_gt (fun h => v ⟨i,by omega,h⟩)
        omega
    have := Int.mul_le_mul_of_nonneg_left (down 255 (by omega)) (show 0≤U by omega)
    unfold val at a;omega
  unfold Price
  unfold val at a
  constructor <;> intro eq <;> subst U <;> have := slope (by decide) (by decide) <;> omega

def Only (f : Row) (U R : Int) :=
  ∀ i j, i≤255 → j≤255 → f.bit i=f.bit j → val f U i-val f U j≤R

theorem special (r : Range f M) (a : Only f U R) (kind : U=51 ∨ U=52) :
    0≤R ∧ 254≤2*(R+U*M) ∧ (U-1≤R ∨ 254≤2*R+U*M) := by
  have pos : 0≤R := by have := a 0 0 (by decide) (by decide) rfl;omega
  have d (i j) (u : i≤255) (v : j≤255) (e : f.bit i=f.bit j) :
      (i:Int)-j≤R+U*M := by
    have p := a i j u v e
    unfold val at p
    have := r i j u v
    rcases kind with l|l <;> subst U <;> omega
  have alt (i) : f.bit 255=f.bit 0 ∨ f.bit i=f.bit 0 ∨ f.bit 255=f.bit i := by
    cases f.bit 255 <;> cases f.bit i <;> cases f.bit 0 <;> decide
  refine ⟨pos,?_,?_⟩
  · rcases alt 127 with p|p|p
    · have := d 255 0 (by decide) (by decide) p;omega
    · have := d 127 0 (by decide) (by decide) p;omega
    have := d 255 127 (by decide) (by decide) p;omega
  by_cases l : U-1≤R
  · exact .inl l
  right
  let i := (R+1).toNat
  have le : i≤255 := by unfold i;omega
  have cast : (i:Int)=R+1 := by unfold i;omega
  have skipped : ∃ j, j≤i ∧ f.bit j≠f.bit 0 := by
    apply Classical.byContradiction
    intro no
    have one (j) (le : j≤i) : f.bit j=f.bit 0 :=
      Classical.byContradiction (fun e => no ⟨j,le,e⟩)
    have same (j) (u : j≤i) : f.m j=f.m 0 := by
      induction j with
      | zero => rfl
      | succ j ih =>
        have x := a j (j+1) (by omega) (by omega) ((one j (by omega)).trans (one _ u).symm)
        have y := a (j+1) j (by omega) (by omega) ((one _ u).trans (one _ (by omega)).symm)
        unfold val at x y
        have := ih (by omega)
        rcases kind with e|e <;> subst U <;> omega
    have h := a i 0 le (by decide) (one _ (by omega))
    unfold val at h;rw [same i (by omega)] at h;omega
  obtain ⟨j,v,q⟩ := skipped
  rcases alt j with p|p|p
  · have := d 255 0 (by decide) (by decide) p;omega
  · contradiction
  have := d 255 j (by omega) (by omega) p;omega
#print axioms rowPrice
#print axioms special

end RegisterLimit.Readout
