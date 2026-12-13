import Counting
import UniqueSum

/-! Deterministic approximation of an ordinary integer sum by one arbitrary
finite abelian group register, with nonidentical and nonlinear encoders.
No restriction on the decoder other than its worst-case error. -/
namespace RegisterLower
open UniqueSum Counting
open UniqueSum.Group
variable {G : Type} [Group G]

def accum : Nat → (Nat → G) → G
  | 0, _ => 0
  | i+1, f => f i + accum i f

abbrev Inputs := Nat → Nat
abbrev Code (G : Type) := Nat → Nat → G
def msg (t : Nat) (e : Code G) (x : Inputs) := accum t (fun i => e i (x i))
def Fits (t n : Nat) (x : Inputs) := ∀ i, i<t → x i ≤ n

def Collision (t n D : Nat) (e : Code G) : Prop :=
  ∀ x y, Fits t n x → Fits t n y → msg t e x = msg t e y →
    count t x ≤ count t y + 2*D

theorem least (P : Nat → Prop) (m : Nat) (h : P m) :
    ∃ k, P k ∧ ∀ j, P j → k ≤ j := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases ex : ∃ j, j<m ∧ P j
    · obtain ⟨j,hj,p⟩ := ex
      exact ih j hj p
    · exact ⟨m,h,fun j pj => Nat.le_of_not_gt fun hj => ex ⟨j,hj,pj⟩⟩

omit [Group G] in
theorem maxGap (n : Nat) (f : Nat → G) :
    ∃ p : Nat × Nat, p.2 ≤ p.1 ∧ p.1 ≤ n ∧ f p.1 = f p.2 ∧
      ∀ x y, x ≤ n → y ≤ x → f x = f y → x-y ≤ p.1-p.2 := by
  let P := fun j => ∃ x y : Nat, x ≤ n ∧ y ≤ x ∧ f x = f y ∧ j = n-(x-y)
  have h : P n := ⟨0,0,by omega,by omega,rfl,by omega⟩
  obtain ⟨j,⟨a,b,ha,hb,e,rfl⟩,best⟩ := least P n h
  refine ⟨(a,b), hb, ha, e, ?_⟩
  intro x y hx hy eq
  have := best _ ⟨x,y,hx,hy,eq,rfl⟩
  dsimp
  omega

theorem gapBudget (t n D : Nat) (e : Code G) (c : Collision t n D e) :
    ∃ gap : Inputs, count t gap ≤ 2*D ∧ ∀ i x y, x ≤ n → y ≤ x →
      e i x = e i y → x-y ≤ gap i := by
  let p := fun i => Classical.choose (maxGap n (e i))
  have spec (i) : (p i).2 ≤ (p i).1 ∧ (p i).1 ≤ n ∧ e i (p i).1 = e i (p i).2 ∧
      ∀ x y, x ≤ n → y ≤ x → e i x = e i y → x-y ≤ (p i).1-(p i).2 :=
    Classical.choose_spec (maxGap n (e i))
  let a := fun i => (p i).1
  let b := fun i => (p i).2
  let gap := fun i => a i-b i
  have f : (fun i => e i (a i)) = (fun i => e i (b i)) := funext fun i => (spec i).2.2.1
  have eq : a = fun i => gap i+b i := funext fun i => (Nat.sub_add_cancel (spec i).1).symm
  have h := c a b (fun i _ => (spec i).2.1)
    (fun i _ => Nat.le_trans (spec i).1 (spec i).2.1) (by unfold msg; rw [f])
  have h' : count t a = count t gap + count t b := by
    calc
      _ = count t (fun i => gap i+b i) := congrArg (count t) eq
      _ = _ := Counting.add _ _ _
  exact ⟨gap, by omega, fun i => (spec i).2.2.2⟩

def Minimal (t : Nat) (e : Code G) (z : Inputs) :=
  ∀ x, (∀ i, i<t → x i ≤ z i) → msg t e x = msg t e z →
    ∀ i, i<t → x i = z i

theorem equalCount (t : Nat) (x z : Inputs) (le : ∀ i, i<t → x i ≤ z i)
    (h : count t z ≤ count t x) : ∀ i, i<t → x i = z i := by
  induction t with
  | zero => omega
  | succ t ih =>
    have a := Counting.mono t x z fun i hi => le i (by omega)
    have b := le t (by omega)
    rw [count,count] at h
    intro i hi
    by_cases eq : i=t
    · subst i; omega
    · exact ih (fun j hj => le j (by omega)) (by omega) i (by omega)

theorem minimum (t n D : Nat) (e : Code G) (c : Collision t n D e) :
    ∃ z, Fits t n z ∧ Minimal t e z ∧ t*n ≤ count t z + 2*D := by
  let u : Inputs := fun _ => n
  let P := fun k => ∃ x, Fits t n x ∧ msg t e x = msg t e u ∧ count t x = k
  have hu : Fits t n u := fun _ _ => Nat.le_refl _
  obtain ⟨k,⟨z,hz,eq,rfl⟩,best⟩ := least P _ ⟨u,hu,rfl,rfl⟩
  refine ⟨z,hz,?_,?_⟩
  · intro x le hx
    exact equalCount t x z le (best _ ⟨x,fun i hi => Nat.le_trans (le i hi) (hz i hi),
      hx.trans eq,rfl⟩)
  · have h := c u z hu hz eq.symm
    unfold u at h
    rwa [Counting.const] at h

theorem rightZero (x : G) : x + 0 = x := by rw [add_comm,zero_add]
theorem cancel (a b c : G) (h : a+b = a+c) : b=c := by
  have e := congrArg (fun x => -a+x) h
  dsimp at e
  rwa [← add_assoc,← add_assoc,neg_add,zero_add,zero_add] at e

def Cell (f : Nat → G) (z : Nat) (g : G) := ∃ x, x ≤ z ∧ f x + g = f z
def Region (t : Nat) (e : Code G) (z : Inputs) (g : G) :=
  ∃ x : Inputs, (∀ i, i<t → x i ≤ z i) ∧ msg t e x + g = msg t e z

theorem cell0 (f : Nat → G) (z : Nat) : Cell f z 0 := ⟨z,by omega,rightZero _⟩
theorem region0 (t : Nat) (e : Code G) (z : Inputs) : Region t e z 0 :=
  ⟨z,fun _ _ => Nat.le_refl _,rightZero _⟩

def extend (t a : Nat) (x : Inputs) : Inputs := fun i => if i=t then a else x i

theorem extend_msg (t a : Nat) (x : Inputs) (e : Code G) :
    msg (t+1) e (extend t a x) = e t a + msg t e x := by
  have aux (k : Nat) (h : k ≤ t) : msg k e (extend t a x) = msg k e x := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change e k (extend t a x k) + msg k e (extend t a x) = e k (x k) + msg k e x
      rw [ih (by omega),show extend t a x k = x k by simp [extend,show k≠t by omega]]
  change e t (extend t a x t) + msg t e (extend t a x) = _
  rw [aux t (by omega),show extend t a x t = a by simp [extend]]

theorem extle (t a : Nat) (x z : Inputs) (ha : a ≤ z t)
    (le : ∀ i, i<t → x i ≤ z i) : ∀ i, i<t+1 → extend t a x i ≤ z i := by
  intro i hi
  unfold extend
  split
  · subst i; exact ha
  · exact le i (by omega)

theorem shorter (t : Nat) (e : Code G) (z : Inputs) (h : Minimal (t+1) e z) :
    Minimal t e z := by
  intro x le eq i hi
  have r := h (extend t (z t) x) (extle _ _ _ _ (by omega) le)
    (by rw [extend_msg,eq]; rfl) i (by omega)
  simpa [extend,show i≠t by omega] using r

theorem combine (t : Nat) (e : Code G) (z x : Inputs) (j : Nat) (a b : G)
    (ha : e t j+a = e t (z t)) (hb : msg t e x+b = msg t e z) :
    msg (t+1) e (extend t j x) + (a+b) = msg (t+1) e z := by
  rw [extend_msg,add_assoc,← add_assoc (msg t e x),add_comm (msg t e x) a,
    add_assoc a, hb, ← add_assoc,ha]
  rfl

theorem join (t : Nat) (e : Code G) (z : Inputs) :
    ∀ g, plus (Cell (e t) (z t)) (Region t e z) g → Region (t+1) e z g := by
  rintro _ ⟨a,b,⟨j,hj,e1⟩,⟨x,hx,e2⟩,rfl⟩
  exact ⟨extend t j x,extle _ _ _ _ hj hx,combine _ _ _ _ _ _ _ e1 e2⟩

theorem uniq (t : Nat) (e : Code G) (z : Inputs) (h : Minimal (t+1) e z) :
    ∀ a b, Cell (e t) (z t) a → Region t e z b → a+b=0 → a=0 ∧ b=0 := by
  rintro a b ⟨j,hj,e1⟩ ⟨x,hx,e2⟩ eq
  have r := combine _ _ _ _ _ _ _ e1 e2
  rw [eq,rightZero] at r
  have k := h (extend t j x) (extle _ _ _ _ hj hx) r t (by omega)
  have same : j=z t := by simpa [extend] using k
  rw [same] at e1
  have zero := cancel _ _ _ (e1.trans (rightZero _).symm)
  rw [zero,zero_add] at eq
  exact ⟨zero,eq⟩

noncomputable def cost (f : Nat → G) (z : Nat) := card (Cell f z)-1

theorem budget (t : Nat) (e : Code G) (z : Inputs) (h : Minimal t e z) :
    count t (fun i => cost (e i) (z i)) + 1 ≤ card (Region t e z) := by
  induction t with
  | zero => exact positive (region0 0 e z)
  | succ t ih =>
    have a := ih (shorter t e z h)
    have b := scherk _ _ (cell0 (e t) (z t)) (region0 t e z) (uniq t e z h)
    have c := UniqueSum.mono (join t e z)
    have p := positive (cell0 (e t) (z t))
    rw [count]
    unfold cost at *
    omega

def changes (f : Nat → G) (z m : Nat) : G → Prop :=
  fun g => g=0 ∨ ∃ x, x<m ∧ f x+g=f z

theorem size (f : Nat → G) (z k : Nat) (sep : ∀ x, x<z → f x ≠ f z)
    (hg : ∀ x y, x ≤ z → y ≤ x → f x = f y → x-y ≤ k)
    (m : Nat) (hm : m ≤ z) : m ≤ (card (changes f z m)-1)*(k+1) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h : m = 0
    · omega
    let u := m-1
    let p := u-k
    let g := -f u+f z
    have hu : u < m := by unfold u; omega
    have hp : p < m := by unfold p; omega
    have e : f u + g = f z := by
      unfold g
      rw [← add_assoc,add_comm (f u),neg_add,zero_add]
    have bad : ¬ changes f z p g := by
      rintro (eq|⟨x,hx,ex⟩)
      · rw [eq,rightZero] at e
        exact sep u (by omega) e
      · have same := cancel g (f u) (f x) (by rw [add_comm g,add_comm g,e,ex])
        have b := hg u x (by omega) (by unfold p at hx; omega) same
        unfold p at hx
        omega
    have sub : ∀ g, changes f z p g → changes f z m g := by
      rintro y (rfl|⟨x,hx,ex⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨x,by omega,ex⟩
    have big := inc sub bad (Or.inr ⟨u,hu,e⟩)
    have pos := positive (A:=changes f z p) (Or.inl rfl)
    have prev := ih p hp (by omega)
    have b := Nat.mul_le_mul_right (k+1)
      (show card (changes f z p)-1+1 ≤ card (changes f z m)-1 by omega)
    rw [Nat.add_mul,Nat.one_mul] at b
    have : m ≤ p+(k+1) := by unfold p u; omega
    omega

theorem pay (f : Nat → G) (z k : Nat) (sep : ∀ x, x<z → f x ≠ f z)
    (hg : ∀ x y, x ≤ z → y ≤ x → f x = f y → x-y ≤ k) :
    z ≤ cost f z*(k+1) := by
  have h := size f z k sep hg z (by omega)
  have sub : ∀ g, changes f z z g → Cell f z g := by
    rintro g (rfl|⟨x,hx,ex⟩)
    · exact cell0 _ _
    · exact ⟨x,by omega,ex⟩
  have := UniqueSum.mono sub
  exact Nat.le_trans h (Nat.mul_le_mul_right _ (by unfold cost; omega))

theorem sep (t : Nat) (e : Code G) (z : Inputs) (h : Minimal t e z) (i : Nat) (hi : i<t) :
    ∀ x, x<z i → e i x ≠ e i (z i) := by
  intro x hx eq
  have same : (fun j => e j (extend i x z j)) = (fun j => e j (z j)) := by
    funext j
    by_cases h : j=i
    · subst j; simpa [extend] using eq
    · simp [extend,h]
  have le : ∀ j, j<t → extend i x z j ≤ z j := by
    intro j _
    unfold extend
    split
    · subst j; omega
    · omega
  have r := h _ le (by unfold msg; rw [same]) i hi
  have : x=z i := by simpa [extend] using r
  omega

theorem am (a b c : Nat) (h : c*c ≤ a*b) : 2*c ≤ a+b := by
  have u : 2*(a*b) ≤ a*a+b*b := by
    rcases Nat.le_total a b with le|le
    · have r := Nat.mul_le_mul_left (b-a) le
      rw [Nat.sub_mul,Nat.sub_mul,Nat.mul_comm b a] at r
      have l := Nat.mul_le_mul_left a le
      have v := Nat.mul_le_mul_right b le
      omega
    · have r := Nat.mul_le_mul_left (a-b) le
      rw [Nat.sub_mul,Nat.sub_mul,Nat.mul_comm b a] at r
      have l := Nat.mul_le_mul_left b le
      have v := Nat.mul_le_mul_right a le
      rw [Nat.mul_comm b a] at l v
      omega
  by_cases bad : a+b < 2*c
  · have p := Nat.mul_lt_mul_of_pos_left bad (show 0<2*c by omega)
    have q := Nat.mul_le_mul_right (a+b) (Nat.le_of_lt bad)
    have r := Nat.lt_of_le_of_lt q p
    rw [Nat.add_mul,Nat.mul_add a,Nat.mul_add b,Nat.mul_comm b a,
        show 2*c*(2*c)=4*(c*c) by change 2*c*(2*c)=2*2*(c*c); ac_rfl] at r
    omega
  · omega

theorem localAM (b t n z k q : Nat) (hz : z ≤ n) (h : z ≤ q*k) :
    4*b*t*z ≤ 4*b*b*q + t*t*n*k := by
  have a := Nat.mul_le_mul hz h
  have r := Nat.mul_le_mul_left ((2*b*t)*(2*b*t)) a
  have sq : (2*b*t*z)*(2*b*t*z) ≤ (4*b*b*q)*(t*t*n*k) := by
    rw [show 2*b*t*z*(2*b*t*z) = (2*b*t)*(2*b*t)*(z*z) by ac_rfl]
    apply Nat.le_trans r
    apply Nat.le_of_eq
    change _ = (2*2*b*b*q)*(t*t*n*k)
    ac_rfl
  rw [show 4*b*t*z = 2*(2*b*t*z) by change 2*2*b*t*z = _; ac_rfl]
  exact am _ _ _ sq

theorem totalCost (t n D : Nat) (z gap q : Inputs) (fit : Fits t n z)
    (spread : t*n ≤ count t z + 2*D)
    (budgeted : count t gap ≤ 2*D)
    (unit : ∀ i, i<t → z i ≤ q i*(gap i+1)) :
    t*(t*n-2*D) ≤ 2*count t q*(t+2*D) := by
  by_cases empt : t=0
  · simp [empt]
  let b := t+2*D
  have hb : 0<b := by unfold b; omega
  have upper := Nat.mul_le_mul_left t (show t*n-2*D ≤ count t z by omega)
  by_cases small : 4*D ≤ t*n
  · have point := Counting.mono t _ _ (fun i hi => localAM b t n (z i)
      (gap i+1) (q i) (fit i hi) (unit i hi))
    rw [Counting.scale,Counting.add,Counting.scale,Counting.scale,
      Counting.add,Counting.const,Nat.mul_one] at point
    have us := Nat.mul_le_mul_left (t*t*n) (show count t gap+t ≤ b by unfold b; omega)
    have left : 4*t*count t z ≤ 4*count t q*b + t*(t*n) := by
      apply Nat.le_of_mul_le_mul_right _ hb
      rw [Nat.add_mul,show 4*t*count t z*b = 4*b*t*count t z by ac_rfl,
        show 4*count t q*b*b = 4*b*b*count t q by ac_rfl,← Nat.mul_assoc t t]
      omega
    have low := Nat.mul_le_mul_left t (show t*n ≤ 2*count t z by omega)
    rw [Nat.mul_left_comm t 2] at low
    rw [Nat.mul_assoc,Nat.mul_assoc] at left
    rw [Nat.mul_assoc]
    unfold b at left
    omega
  · have est := Counting.mono t z (fun i => n*q i) (fun i hi => by
      have u := unit i hi
      dsimp
      by_cases zero : q i = 0
      · rw [zero,Nat.zero_mul] at u
        omega
      · have h := Nat.mul_le_mul_left n (show 1 ≤ q i by omega)
        rw [Nat.mul_one] at h
        exact Nat.le_trans (fit i hi) h)
    rw [Counting.scale] at est
    have r := Nat.mul_le_mul_left t est
    rw [← Nat.mul_assoc] at r
    have p := Nat.mul_le_mul_right (count t q) (show t*n ≤ 2*(t+2*D) by omega)
    rw [Nat.mul_right_comm 2] at p
    omega

theorem lower (t n D : Nat) (e : Code G) (c : Collision t n D e) :
    t*(t*n-2*D) ≤ 2*((Group.elems (G:=G)).length-1)*(t+2*D) := by
  obtain ⟨z,fit,h,spread⟩ := minimum t n D e c
  obtain ⟨gap,spend,loc⟩ := gapBudget t n D e c
  let q : Inputs := fun i => cost (e i) (z i)
  have hq := budget t e z h
  have r := bound (Region t e z)
  have b : count t q ≤ (Group.elems (G:=G)).length-1 := by unfold q; omega
  have u : ∀ i, i<t → z i ≤ q i*(gap i+1) := fun i hi =>
    pay (e i) (z i) (gap i) (sep _ _ _ h i hi)
      (fun x y hx => loc i x y (Nat.le_trans hx (fit i hi)))
  exact Nat.le_trans (totalCost t n D z gap q fit spread spend u)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 b))

#print axioms budget
#print axioms lower

end RegisterLower
