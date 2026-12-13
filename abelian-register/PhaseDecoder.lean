import PhaseCapacity

/-! The decoder is uniquely determined on every interior level.
A lower endpoint needs a positive code in each shifted row. An upper
endpoint needs no code beyond the ordinary last full level. -/
namespace Slope
open UniqueSum UniqueSum.Group RegisterLower Counting
variable {G : Type} [Group G] {d : G}
variable {t N c r D : Nat} {e : RegisterLower.Code G} {dec : G → Nat} {h : Nat → Nat}

theorem phaseForcedDecoder (works : Register.Works t N D e dec)
    (rect : (r+1)*(c+1)=N+1) (budget : r*t=2*D)
    (small : ∀ i, i<t → h i≤r)
    (form : ∀ i, i<t → ∀ x, x≤N → e i x = mul d ((x+h i)/(r+1))+e i 0)
    (k : Nat) (lo : count t (fun i => if h i=0 then 0 else 1)≤k) (hi : k≤c*t) :
    dec (mul d k+msg t e (fun _ => 0))+count t h=(r+1)*k+D := by
  have endp : (r+1)*c+r=N := by rw [Nat.mul_succ] at rect; omega
  have make (q : Inputs) (sum : count t q=k) (p : Nat) (hp : p≤r)
      (lower : ∀ i, i<t → h i≤(r+1)*q i+p)
      (upper : ∀ i, i<t → (r+1)*q i+p≤N+h i) :
      ∃ x, Fits t N x ∧ count t x+count t h=(r+1)*k+t*p ∧
        msg t e x=mul d k+msg t e (fun _ => 0) := by
    let x := fun i => (r+1)*q i+p-h i
    have fit : Fits t N x := by
      intro i hi
      have := upper i hi
      unfold x
      omega
    have eq (i : Nat) (hi : i<t) : x i+h i=(r+1)*q i+p := Nat.sub_add_cancel (lower i hi)
    refine ⟨x,fit,?_,?_⟩
    · have matching : count t (fun i => x i+h i) = count t (fun i => (r+1)*q i+p) :=
        Nat.le_antisymm (Counting.mono _ _ _ (fun i hi => Nat.le_of_eq (eq i hi)))
          (Counting.mono _ _ _ (fun i hi => Nat.le_of_eq (eq i hi).symm))
      rwa [Counting.add,Counting.add,Counting.scale,Counting.const,sum] at matching
    · rw [←sum]
      apply phaseSum
      intro i hi
      have atRow := form i hi _ (fit i hi)
      rwa [eq i hi,Nat.mul_add_div (by omega),Nat.div_eq_of_lt (by omega : p<r+1),
        Nat.add_zero] at atRow
  let z := fun i => if h i=0 then 0 else 1
  let a := count t z
  change a≤k at lo
  let low := fun i => z i+min c (k-a-i*c)
  have lowSum : count t low=k := by
    unfold low
    rw [Counting.add,phaseLowLevel,Nat.mul_comm t c,Nat.min_eq_left (by omega : k-a≤c*t)]
    change a+(k-a)=k
    omega
  obtain ⟨x,xfit,sx,cx⟩ := make low lowSum 0 (Nat.zero_le _)
    (by
      intro i hi
      by_cases eq : h i=0
      · rw [eq]; exact Nat.zero_le _
      · have p : 1≤low i := by simp [low,z,eq]
        exact Nat.le_trans (small i hi) (Nat.le_trans (by omega : r≤r+1)
          (Nat.le_mul_of_pos_right _ p)))
    (by
      intro i _
      have bound := Nat.mul_le_mul_left (r+1) (Nat.min_le_left c (k-a-i*c))
      unfold low z
      rw [Nat.mul_add]
      split <;> simp only [Nat.mul_zero,Nat.mul_one] <;> omega)
  let high := fun i => min c (k-i*c)
  have highSum : count t high=k := by
    unfold high
    rw [phaseLowLevel,Nat.mul_comm t c,Nat.min_eq_left hi]
  obtain ⟨y,yfit,sy,cy⟩ := make high highSum r (Nat.le_refl _)
    (fun i hi => Nat.le_trans (small i hi) (Nat.le_add_left _ _))
    (by
      intro i _
      have := Nat.mul_le_mul_left (r+1) (Nat.min_le_left c (k-i*c))
      unfold high
      omega)
  have left := (works x xfit).2
  have right := (works y yfit).1
  rw [cx] at left
  rw [cy] at right
  rw [Nat.mul_zero] at sx
  rw [Nat.mul_comm t r,budget] at sy
  omega

#print axioms phaseForcedDecoder
end Slope
