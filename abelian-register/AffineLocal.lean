import Counting

/-! The range of an integer-valued encoder and the range of its affine
    reconstruction residual on one finite input alphabet. -/
namespace AffineLocal

private theorem extreme (n : Nat) (r : Nat → Nat → Prop)
    (trans : ∀ {i j k}, r i j → r j k → r i k)
    (total : ∀ i j, r i j ∨ r j i) : ∃ j, j≤n ∧ ∀ i, i≤n → r i j := by
  induction n with
  | zero =>
    refine ⟨0,by decide,?_⟩
    intro i hi
    have : i=0 := by omega
    subst i
    exact (total 0 0).elim id id
  | succ n ih =>
    obtain ⟨j,hj,best⟩ := ih
    rcases total j (n+1) with h|h
    · refine ⟨n+1,Nat.le_refl _,?_⟩
      intro i hi
      by_cases below : i≤n
      · exact trans (best i below) h
      · have : i=n+1 := by omega
        subst i
        exact (total _ _).elim id id
    · refine ⟨j,by omega,?_⟩
      intro i hi
      by_cases below : i≤n
      · exact best i below
      · have : i=n+1 := by omega
        simpa only [this] using h

private theorem ends (n : Nat) (f : Nat → Nat) :
    ∃ lo hi, lo≤n ∧ hi≤n ∧ ∀ i, i≤n → f lo≤f i ∧ f i≤f hi := by
  obtain ⟨lo,hl,small⟩ := extreme n (fun i j => f j≤f i)
    (fun a b => Nat.le_trans b a) (fun i j => Nat.le_total (f j) (f i))
  obtain ⟨hi,hh,big⟩ := extreme n (fun i j => f i≤f j)
    (fun a b => Nat.le_trans a b) (fun i j => Nat.le_total (f i) (f j))
  exact ⟨lo,hi,hl,hh,fun i h => ⟨small i h,big i h⟩⟩

theorem localBound (n g : Nat) (hg : 0<g) (f : Nat → Nat) :
    ∃ (lo hi u v c e : Nat), lo≤n ∧ hi≤n ∧ u≤n ∧ v≤n ∧ f hi=f lo+c ∧
      u+g*f v=v+g*f u+e ∧ min n (g-1)≤e ∧ n≤g*c+e := by
  obtain ⟨lo,hi,hlo,hhi,F⟩ := ends n f
  let z := fun x => x+g*(f hi-f x)
  have value (x : Nat) (hx : x≤n) : z x+g*f x=x+g*f hi := by
    unfold z
    rw [Nat.add_assoc,←Nat.mul_add,Nat.sub_add_cancel (F x hx).2]
  obtain ⟨v,u,hv,hu,Z⟩ := ends n z
  let c := f hi-f lo
  let e := z u-z v
  have width : f hi=f lo+c := by have := (F lo hlo).2; unfold c; omega
  have span : z u=z v+e := by have := (Z u hu).1; unfold e; omega
  refine ⟨lo,hi,u,v,c,e,hlo,hhi,hu,hv,width,?_,?_,?_⟩
  · have := value u hu
    have := value v hv
    omega
  · by_cases positive : 0<v
    · let x := v-1
      have hx : x≤n := by unfold x; omega
      have adjacent : v=x+1 := by unfold x; omega
      have := value v hv
      have := value x hx
      obtain ⟨vlow,xhigh⟩ := Z x hx
      have gap : f x+1≤f v := by
        by_cases h : f v≤f x
        · have := Nat.mul_le_mul_left g h
          omega
        · omega
      have step := Nat.mul_le_mul_left g gap
      rw [Nat.mul_add,Nat.mul_one] at step
      omega
    · have zero : v=0 := by omega
      subst v
      let x := min n (g-1)
      have hx : x≤n := Nat.min_le_left _ _
      have xg : x<g := by have := Nat.min_le_right n (g-1); unfold x; omega
      have := value 0 (Nat.zero_le _)
      have := value x hx
      obtain ⟨vlow,xhigh⟩ := Z x hx
      have order : f x≤f 0 := by
        by_cases h : f 0+1≤f x
        · have step := Nat.mul_le_mul_left g h
          rw [Nat.mul_add,Nat.mul_one] at step
          omega
        · omega
      have := Nat.mul_le_mul_left g order
      change x≤e
      omega
  · have := value n (Nat.le_refl _)
    have := value 0 (Nat.zero_le _)
    have := (Z n (Nat.le_refl _)).2
    have := (Z 0 (Nat.zero_le _)).1
    have := Nat.mul_le_mul_left g (F n (Nat.le_refl _)).2
    have := Nat.mul_le_mul_left g (F 0 (Nat.zero_le _)).1
    have mulWidth := congrArg (fun k => g*k) width
    change g*f hi=g*(f lo+c) at mulWidth
    rw [Nat.mul_add] at mulWidth
    omega

#print axioms localBound
end AffineLocal
