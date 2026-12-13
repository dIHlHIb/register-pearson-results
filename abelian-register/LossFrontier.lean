import MaxLoss

/-! A separable necessary condition for any finite abelian aggregate. -/
namespace LossFrontier
open UniqueSum RegisterLower Counting
open UniqueSum.Group

variable {G : Type} [Group G]

private theorem neg_inj (a b : G) (h : -a = -b) : a=b := by
  apply cancel (-a)
  rw [neg_add,h,neg_add]

theorem certificate (t n D M : Nat) (ok : Register.Feasible t n D M) :
    ∃ r : Inputs, Fits t n r ∧ count t r ≤ 2*D ∧
      count t (fun i => n/(r i+1)) ≤ M-1 := by
  obtain ⟨G,group,rfl,f,d,h⟩ := ok
  have coll := Register.collision h
  let p := fun i => Classical.choose (maxGap n (f i))
  let δ : Inputs := fun i => (p i).1 - (p i).2
  have spec (i) : (p i).2 ≤ (p i).1 ∧ (p i).1 ≤ n ∧ f i (p i).1 = f i (p i).2 ∧
      ∀ x y, x ≤ n → y ≤ x → f i x = f i y → x-y ≤ δ i :=
    Classical.choose_spec (maxGap n (f i))
  have pick : ∀ i, ∃ a b, b≤a ∧ a≤n ∧ f i a=f i b ∧ δ i=a-b :=
    fun i => ⟨_,_,(spec i).1,(spec i).2.1,(spec i).2.2.1,rfl⟩
  let v := MaxLoss.table n f δ
  let e : Code G := fun i j => v i (n-j)
  obtain ⟨r,fit,allowed,mini⟩ := MaxLoss.maximize t n D v
    (by intro i; simp [v,MaxLoss.table]) (MaxLoss.action t n D f coll δ pick)
  let z : Inputs := fun i => n-r i
  change Minimal t e z at mini
  have q := budget t e z mini
  have cap := bound (Region t e z)
  refine ⟨r,fit,allowed,?_⟩
  have point (i : Nat) (hi : i<t) : n/(r i+1) ≤ cost (e i) (z i) := by
    have ri := fit i hi
    have sep' := sep _ _ _ mini i hi
    have normal (x : Nat) (hx : x<z i) : e i x = f i n + -(f i x) := by
      have neq := sep' x hx
      have hδ : δ i < n-x := by
        by_cases fail : n-x ≤ δ i
        · have also : n-z i ≤ δ i := by omega
          simp [e,v,MaxLoss.table,fail,also] at neq
        · omega
      have eq : n-(n-x) = x := by unfold z at hx; omega
      simp [e,v,MaxLoss.table,Nat.not_le_of_lt hδ,eq]
    have nonzero (x : Nat) (hx : x<z i) : n-x>δ i := by
      by_cases fail : n-x ≤ δ i
      · have also : n-z i ≤ δ i := by omega
        have := sep' x hx
        simp [e,v,MaxLoss.table,fail,also] at this
      · omega
    have small : δ i ≤ r i := by
      by_cases endp : r i=n
      · have := (spec i).2.1
        unfold δ
        omega
      · have p' := nonzero (n-r i-1) (by unfold z; omega)
        omega
    have same (x y : Nat) (hx : x ≤ z i) (hy : y ≤ x) (eq : e i x=e i y) :
        x-y ≤ r i := by
      by_cases last : x=z i
      · by_cases same : y=x
        · omega
        · exact False.elim (sep' y (by omega) (eq.symm.trans (by rw [last])))
      · rw [normal x (by omega), normal y (by omega)] at eq
        have equality := neg_inj (f i x) (f i y) (cancel (f i n) _ _ eq)
        have := (spec i).2.2.2 x y (by unfold z at hx; omega) hy equality
        omega
    have lower := pay _ _ _ sep' same
    unfold z at lower
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul (Nat.zero_lt_succ _)).mpr
    rw [Nat.succ_mul, Nat.succ_eq_add_one]
    unfold z
    omega
  have compare := Counting.mono t _ _ point
  omega

#print axioms certificate
end LossFrontier

