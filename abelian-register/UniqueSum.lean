import Std

namespace UniqueSum

class Group (G : Type) extends Add G, Zero G, Neg G where
  add_assoc : ∀ a b c : G, a + b + c = a + (b + c)
  add_comm : ∀ a b : G, a + b = b + a
  zero_add : ∀ a : G, 0 + a = a
  neg_add : ∀ a : G, -a + a = 0
  elems : List G
  nodup : elems.Nodup
  complete : ∀ x : G, x ∈ elems

variable {G : Type} [Group G]

noncomputable def card (P : G → Prop) : Nat := by
  classical
  exact (Group.elems.filter (fun x : G => decide (P x))).length

def plus (A B : G → Prop) : G → Prop :=
  fun g => ∃ a b, A a ∧ B b ∧ a + b = g

private noncomputable def countIn {α : Type} (P : α → Prop) (s : List α) : Nat := by
  classical
  exact (s.filter (fun x => decide (P x))).length

open Classical in
private theorem count_cons {α : Type} (P : α → Prop) (x : α) (s : List α) :
    countIn P (x::s) = (if P x then 1 else 0) + countIn P s := by
  classical
  by_cases h : P x <;> simp [countIn, List.filter_cons, h, Nat.add_comm]

private theorem count_mono {α : Type} {P Q : α → Prop} (h : ∀ x, P x → Q x) (s : List α) :
    countIn P s ≤ countIn Q s := by
  induction s with
  | nil => exact Nat.le_refl 0
  | cons x s ih =>
    classical
    rw [count_cons, count_cons]
    by_cases p : P x <;> by_cases q : Q x <;> simp_all <;> omega

theorem mono {A B : G → Prop} (sub : ∀ g, A g → B g) : card A ≤ card B :=
  count_mono sub Group.elems

theorem bound (A : G → Prop) : card A ≤ (Group.elems (G := G)).length := by
  classical
  exact List.length_filter_le _ _

private theorem count_inc {α : Type} {P Q : α → Prop} {x : α} (sub : ∀ t, P t → Q t)
    (hp : ¬ P x) (hq : Q x) (s : List α) (mem : x ∈ s) :
    countIn P s + 1 ≤ countIn Q s := by
  classical
  induction s with
  | nil => simp at mem
  | cons y s ih =>
    rw [count_cons, count_cons]
    rcases List.mem_cons.mp mem with rfl | hm
    · have := count_mono sub s
      simp [hp, hq] <;> omega
    · have := ih hm
      by_cases p : P y <;> by_cases q : Q y <;> simp_all <;> omega

theorem inc {A B : G → Prop} {g : G} (sub : ∀ x, A x → B x) (ha : ¬ A g) (hb : B g) :
    card A + 1 ≤ card B := count_inc sub ha hb _ (Group.complete g)

theorem positive {A : G → Prop} (h : A 0) : 1 ≤ card A := by
  have ht := inc (A := fun _ : G => False) (B := A) (fun _ p => p.elim) (fun p => p) h
  omega

private theorem congrCard {P Q : G → Prop} (h : ∀ x, P x ↔ Q x) : card P = card Q :=
  Nat.le_antisymm (mono (fun x => (h x).mp)) (mono (fun x => (h x).mpr))

private theorem singleton_count {α : Type} [DecidableEq α] (x : α) (s : List α) (nd : s.Nodup) :
    s.count x = (if x ∈ s then 1 else 0) := by
  induction s with
  | nil => simp
  | cons y s ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp nd
    by_cases hy : y = x
    · subst y
      simp [List.count_cons, ih ht, hn]
    · have hy' := Ne.symm hy
      simp [List.count_cons, ih ht, hy, hy']

private theorem cardSingle (x : G) : card (fun y => y = x) = 1 := by
  classical
  unfold card
  change (List.filter (fun y => decide (y = x)) Group.elems).length = 1
  have eqc : ∀ s : List G, (List.filter (fun y => decide (y = x)) s).length = s.count x := by
    intro s
    induction s with
    | nil => rfl
    | cons y s ih =>
      by_cases h : y = x <;> simp [List.count_cons, List.filter_cons, h, ih, Nat.add_comm, beq_iff_eq]
  rw [eqc, singleton_count x _ Group.nodup]
  simp [Group.complete]

@[local simp] private theorem leftZero (x : G) : 0 + x = x := Group.zero_add x
@[local simp] private theorem rightZero (x : G) : x + 0 = x := by rw [Group.add_comm, leftZero]
@[local simp] private theorem negLeft (x : G) : -x + x = 0 := Group.neg_add x
@[local simp] private theorem negRight (x : G) : x + -x = 0 := by rw [Group.add_comm, negLeft]
@[local simp] private theorem negAdd (x y : G) : -x + (x + y) = y := by rw [← Group.add_assoc, negLeft, leftZero]
@[local simp] private theorem addNeg (x y : G) : x + (-x + y) = y := by rw [← Group.add_assoc, negRight, leftZero]

private theorem translateCard (a : G) (P : G → Prop) : card (fun x => P (a+x)) = card P := by
  classical
  let ts := Group.elems.map (fun x : G => a + x)
  have inj : ∀ x y : G, a+x = a+y → x=y := fun x y e => by
    simpa using congrArg (fun v => -a+v) e
  have nd : ts.Nodup := by
    exact List.pairwise_map.mpr (List.Pairwise.imp (fun h e => h (inj _ _ e)) Group.nodup)
  have cover (x : G) : x ∈ ts := List.mem_map.mpr ⟨-a + x, Group.complete _, addNeg _ _⟩
  have perm : ts.Perm Group.elems := List.perm_iff_count.mpr (fun x => by
    rw [singleton_count x ts nd, singleton_count x _ Group.nodup]
    simp [cover, Group.complete])
  have mapc (s : List G) : countIn (fun x => P (a+x)) s = countIn P (s.map (fun x => a+x)) := by
    induction s with
    | nil => rfl
    | cons x s ih => rw [List.map_cons, count_cons, count_cons, ih]
  change countIn _ _ = countIn _ _
  rw [mapc]
  exact (List.Perm.filter _ perm).length_eq

private theorem inclExcl (P Q : G → Prop) :
    card (fun x => P x ∨ Q x) + card (fun x => P x ∧ Q x) = card P + card Q := by
  classical
  have aux (s : List G) : countIn (fun x => P x ∨ Q x) s + countIn (fun x => P x ∧ Q x) s =
      countIn P s + countIn Q s := by
    induction s with
    | nil => rfl
    | cons x s ih =>
      repeat rw [count_cons]
      by_cases p : P x <;> by_cases q : Q x <;> simp [p,q] <;> omega
  exact aux _

-- Translate the right part of a sum to the left and interchange the two B terms.
private theorem interchange (a x y : G) : (a+y)+(-a+x) = x+y := by
  rw [Group.add_comm a y, Group.add_assoc, addNeg, Group.add_comm]

private theorem scherkAt (n : Nat) : ∀ (A B : G → Prop), card B = n → A 0 → B 0 →
    (∀ a b, A a → B b → a+b=0 → a=0 ∧ b=0) → card A + card B ≤ card (plus A B) + 1 := by
  classical
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro A B size az bz unique
    by_cases canGrow : ∃ a b, A a ∧ B b ∧ ¬ A (a+b)
    · obtain ⟨a,b,ha,hb,out⟩ := canGrow
      let T := fun x : G => B (-a+x)
      let bigger := fun x => A x ∨ T x
      let smaller := fun x => B x ∧ A (a+x)
      have nz : bigger 0 := Or.inl az
      have sz : smaller 0 := ⟨bz, by simpa using ha⟩
      have smallerB : ∀ x, smaller x → B x := fun _ h => h.1
      have step := inc (g := b) smallerB (fun h => out h.2) hb
      have lt : card smaller < n := by omega
      have un : ∀ x y, bigger x → smaller y → x+y=0 → x=0 ∧ y=0 := by
        intro x y hx hy ex
        rcases hx with h | h
        · exact unique _ _ h hy.1 ex
        · have xy := unique (a+y) (-a+x) hy.2 h ((interchange a x y).trans ex)
          have ay := unique a y ha hy.1 xy.1
          have xx : x = a := by
            calc
              x = a+(-a+x) := (addNeg a x).symm
              _ = a := by rw [xy.2, rightZero]
          exact ⟨xx.trans ay.1, ay.2⟩
      have sumSub : ∀ z, plus bigger smaller z → plus A B z := by
        intro z hz
        obtain ⟨x,y,hx,hy,ex⟩ := hz
        rcases hx with h | h
        · exact ⟨x,y,h,hy.1,ex⟩
        · exact ⟨a+y,-a+x,hy.2,h,(interchange a x y).trans ex⟩
      have eqSmall : card smaller = card (fun x => A x ∧ T x) := by
        calc
          card smaller = card (fun x => (fun y => A y ∧ T y) (a+x)) := by
            apply congrCard
            intro x
            simp [smaller, T, and_comm]
          _ = _ := translateCard a (fun x => A x ∧ T x)
      have eqT : card T = card B := translateCard (-a) B
      have total : card bigger + card smaller = card A + card B := by
        change card (fun x => A x ∨ T x) + card smaller = _
        rw [eqSmall, inclExcl, eqT]
      have recBound := ih (card smaller) lt bigger smaller rfl nz sz un
      have sumBound := mono sumSub
      omega
    · have closed (a b : G) (ha : A a) (hb : B b) : A (a+b) :=
        Classical.byContradiction (fun hn => canGrow ⟨a,b,ha,hb,hn⟩)
      -- A+b is contained in A and has the same cardinality; therefore 0 belongs to A+b.
      have only (b : G) (hb : B b) : b=0 := by
        let S := fun x : G => A (-b+x)
        have eqS : card S = card A := translateCard (-b) A
        have subS : ∀ x, S x → A x := by
          intro x hx
          have c := closed (-b+x) b hx hb
          rwa [Group.add_comm (-b+x) b, addNeg] at c
        have pre : S 0 := Classical.byContradiction (fun hn => by
          have h := inc subS hn az
          omega)
        have negb : A (-b) := by simpa [S] using pre
        exact (unique (-b) b negb hb (negLeft b)).2
      have one : card B = 1 := by
        rw [congrCard (P := B) (Q := fun x => x=0) (fun x =>
          ⟨only x, fun h => h ▸ bz⟩), cardSingle]
      have contain (x : G) (hx : A x) : plus A B x := ⟨x,0,hx,bz,rightZero x⟩
      have h := mono contain
      omega

theorem scherk (A B : G → Prop) (az : A 0) (bz : B 0)
    (unique : ∀ a b, A a → B b → a + b = 0 → a=0 ∧ b=0) :
    card A + card B ≤ card (plus A B) + 1 :=
  scherkAt (card B) A B rfl az bz unique

#print axioms mono
#print axioms inc
#print axioms positive
#print axioms bound
#print axioms scherk

end UniqueSum
