import Register

namespace MaxLoss
open UniqueSum Counting RegisterLower

variable {G : Type} [Group G]

def table (n : Nat) (f : Code G) (δ : Inputs) : Code G :=
  fun i d => if d≤δ i then 0 else f i n + -(f i (n-d))

private theorem extMsg (t : Nat) (v : Code G) (x y : Inputs) (h : ∀ i, i<t → x i=y i) :
    msg t v x = msg t v y := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change v t (x t) + msg t v x = v t (y t) + msg t v y
    rw [h t (by omega), ih (fun i hi => h i (by omega))]

private theorem swapMiddle (a b c d : G) : (a+b)+(c+d)=(a+c)+(b+d) := by
  rw [Group.add_assoc a b,← Group.add_assoc b c,Group.add_comm b c,
    Group.add_assoc c b,← Group.add_assoc a c]

private theorem addAccum (k : Nat) (u v : Nat → G) :
    accum k (fun i => u i+v i) = accum k u + accum k v := by
  induction k with
  | zero => exact (Group.zero_add 0).symm
  | succ k ih =>
    change (u k+v k)+accum k (fun i => u i+v i) = (u k+accum k u)+(v k+accum k v)
    rw [ih,swapMiddle]

theorem action (t n D : Nat) (f : Code G) (c : Collision t n D f) (δ : Inputs)
    (sel : ∀ i, ∃ a b : Nat, b ≤ a ∧ a ≤ n ∧ f i a=f i b ∧ δ i=a-b) :
    ∀ x, Fits t n x → msg t (table n f δ) x=0 → count t x≤2*D := by
  intro x fit vanishes
  let a := fun i => Classical.choose (sel i)
  let b := fun i => Classical.choose (Classical.choose_spec (sel i))
  have spec (i) : b i≤a i ∧ a i≤n ∧ f i (a i)=f i (b i) ∧ δ i=a i-b i :=
    Classical.choose_spec (Classical.choose_spec (sel i))
  let U : Inputs := fun i => if x i≤δ i then a i else n
  let V : Inputs := fun i => if x i≤δ i then b i else n-x i
  have fu : Fits t n U := by
    intro i _; unfold U; split
    · exact (spec i).2.1
    · omega
  have fv : Fits t n V := by
    intro i _; unfold V; split
    · exact Nat.le_trans (spec i).1 (spec i).2.1
    · omega
  have gain (i : Nat) (hi : i<t) : x i + V i ≤ U i := by
    unfold U V
    have h := fit i hi
    obtain ⟨l,_,_,δeq⟩ := spec i
    split <;> omega
  have eq : (fun i => table n f δ i (x i)+f i (V i)) = (fun i => f i (U i)) := by
    funext i
    by_cases small : x i≤δ i
    · simp [table,V,U,small,Group.zero_add,(spec i).2.2.1]
    · simp [table,V,U,small,Group.add_assoc,Group.neg_add,RegisterLower.rightZero]
  have msgs := congrArg (accum t) eq
  rw [addAccum] at msgs
  change msg t (table n f δ) x + msg t f V = msg t f U at msgs
  rw [vanishes,Group.zero_add] at msgs
  have collision := c U V fu fv msgs.symm
  have cost := Counting.mono t _ _ gain
  rw [Counting.add] at cost
  omega

theorem maximize (t n D : Nat) (v : Code G) (zero : ∀ i,v i 0=0)
    (limit : ∀ x, Fits t n x → msg t v x=0 → count t x≤2*D) :
    ∃ r, Fits t n r ∧ count t r ≤ 2*D ∧
      Minimal t (fun i j => v i (n-j)) (fun i => n-r i) := by
  let e : Code G := fun i j => v i (n-j)
  let u : Inputs := fun _ => n
  have vanishes (j : Nat) : msg j e u=0 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      change v j (n-n) + msg j e u = 0
      rw [Nat.sub_self,zero,ih,Group.zero_add]
  let P := fun k => ∃ x, Fits t n x ∧ msg t e x=0 ∧ count t x=k
  have valid : P (count t u) := ⟨u,fun _ _ => Nat.le_refl _,vanishes t,rfl⟩
  obtain ⟨k,⟨z,fz,eq,rfl⟩,best⟩ := least P _ valid
  have minimal : Minimal t e z := by
    intro x le he
    exact equalCount t x z le (best _ ⟨x,fun i hi => Nat.le_trans (le i hi) (fz i hi),
      he.trans eq,rfl⟩)
  let r : Inputs := fun i => n-z i
  have fr : Fits t n r := fun _ _ => Nat.sub_le _ _
  have same (i : Nat) (hi : i<t) : n-r i=z i := by
    have h := fz i hi; unfold r; omega
  have msgSame := extMsg t e (fun i => n-r i) z same
  refine ⟨r,fr,limit r fr eq,?_⟩
  change Minimal t e (fun i => n-r i)
  intro x low ex i hi
  have below (j : Nat) (hj : j<t) : x j≤z j := by
    have h := low j hj; dsimp only at h; rwa [same j hj] at h
  exact (minimal x below (ex.trans msgSame) i hi).trans (same i hi).symm

#print axioms action
#print axioms maximize
end MaxLoss
