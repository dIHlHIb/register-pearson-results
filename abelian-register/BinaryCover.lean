import BinaryOrder
namespace RegisterLimit.Binary
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero cancel)
open Slope (mul mul_add cancelR)
variable {G : Type} [Group G] {S P : G → Prop} {g x y z : G} {a b n m i j : Nat}


structure Sub (S : G → Prop) : Prop where
  zero : S 0
  add : ∀ {x y}, S x → S y → S (x+y)

theorem Sub.times (s : Sub S) (h : S x) (n : Nat) : S (mul x n) := by
  induction n with
  | zero => exact s.zero
  | succ n ih => exact s.add h ih

theorem Sub.neg (s : Sub S) (e : S x) : S (-x) := by
  obtain ⟨n,p⟩ := periodExists x
  have a : x+mul x (n-1)=0 := by
    change mul x ((n-1)+1)=0
    rw [Nat.sub_add_cancel p.1]
    exact (p.2 _).mpr (Nat.dvd_refl _)
  rw [←oppEq a];exact s.times e _

def cycles (g x : G) := ∃ i : Nat, x=mul g i

theorem cyclesSub (g : G) : Sub (cycles g) := by
  refine ⟨⟨0,rfl⟩,?_⟩
  rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
  exact ⟨_,(mul_add g i j).symm⟩

theorem contains (g : G) : cycles g g := ⟨1,by rw [mul,mul,rightZero]⟩

structure Projects (S : G → Prop) (g : G) (P : G → Prop) (r : G → G) : Prop where
  closed : Sub P
  sub : ∀ x, P x → S x
  member : P g
  fix : r g=g
  image : ∀ x, P x → cycles g (r x)
  add : ∀ x y, P x → P y → r (x+y)=r x+r y

variable {r : G → G}
theorem Projects.zero (h : Projects S g P r) : r 0=0 := by
  have a := h.add _ _ h.closed.zero h.closed.zero
  rw [zero_add] at a
  exact cancel _ _ _ (a.symm.trans (rightZero _).symm)

theorem Projects.times (h : Projects S g P r) (e : P x) (n : Nat) :
    r (mul x n)=mul (r x) n := by
  induction n with
  | zero => exact h.zero
  | succ n ih => rw [mul,mul,h.add _ _ e (h.closed.times e _),ih]

theorem Projects.on (h : Projects S g P r) (i : Nat) : r (mul g i)=mul g i := by
  rw [h.times h.member,h.fix]

theorem Projects.root (h : Projects S g P r) (p : Period g (2^(b+1)))
    (e : mul x (2^(b+1))=0) (l : P (x+x)) :
    ∃ y, cycles g y ∧ y+y=r (x+x) := by
  obtain ⟨i,a⟩ := h.image _ l
  have w : mul (x+x) (2^b)=0 := by
    rw [Nat.pow_succ,Nat.mul_two,mul_add] at e;rw [timesSum,e]
  have m : mul g (i*2^b)=0 := by rw [←timesMul,←a,←h.times l,w,h.zero]
  have q := (p.2 _).mp m
  rw [Nat.pow_succ,Nat.mul_comm i] at q
  obtain ⟨j,rfl⟩ := Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos b) q
  exact ⟨mul g j,⟨j,rfl⟩,by rw [a,Nat.two_mul,mul_add]⟩

theorem nextHalf (s : Sub S) (l : S x) (no : ¬P x)
    (kill : P (mul x (2^b))) : ∃ z, S z ∧ ¬P z ∧ P (z+z) := by
  induction b with
  | zero =>
    rw [Nat.pow_zero,mul,mul,rightZero] at kill;contradiction
  | succ b ih =>
    rw [Nat.pow_succ,Nat.mul_two,mul_add] at kill
    by_cases w : P (mul x (2^b))
    · exact ih w
    exact ⟨_,s.times l _,w,kill⟩


#print axioms Projects.root
end RegisterLimit.Binary
