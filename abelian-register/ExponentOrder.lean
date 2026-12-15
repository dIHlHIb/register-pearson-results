import ExponentSplit
namespace RegisterLimit
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero cancel)
open Slope (mul mul_add cancelR delta delta_spec delta_eq)
variable {G : Type} [Group G] {S : G → Prop} {u j k : Nat} {g x y : G}

variable {a b m n : Nat}
def Period (x : G) (a : Nat) := 0<a ∧ ∀ n, mul x n=0 ↔ a∣n
def Distinct (x : G) (a : Nat) := ∀ i j, i<a → j<a → mul x i=mul x j → i=j

theorem timesMul (x : G) (k n : Nat) : mul (mul x k) n=mul x (k*n) := by
  induction n with
  | zero => simp [mul]
  | succ n ih => rw [Nat.mul_succ,mul_add x (k*n) k,mul,ih,add_comm]

theorem timesSum (x y : G) (n : Nat) : mul (x+y) n=mul x n+mul y n := by
  induction n with
  | zero => simp [mul,zero_add]
  | succ n ih => rw [mul,mul,mul,ih,shuffle]

theorem timesZero (n : Nat) : mul (0:G) n=0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [mul,zero_add,ih]

theorem repeatHit (x : G) : ∃ m, 0<m ∧ mul x m=0 := by
  let n := (Group.elems (G:=G)).length
  apply Classical.byContradiction
  intro no
  have h := Slope.imageLower (mul x) (n+1) (by
    intro i j ij _ e
    apply no
    refine ⟨j-i,by omega,cancel (mul x i) _ _ ?_⟩
    rw [←mul_add,Nat.add_sub_of_le (by omega),rightZero,e])
  have b := bound (Slope.imageN (mul x) (n+1))
  change _≤n at b;omega

theorem periodExists (x : G) : ∃ n, Period x n := by
  obtain ⟨m,p⟩ := repeatHit x
  obtain ⟨a,⟨hp,ha⟩,mn⟩ := RegisterLower.least (fun i => 0<i ∧ mul x i=0) _ p
  have z (k : Nat) : mul x (a*k)=0 := by rw [←timesMul,ha,timesZero]
  refine ⟨a,hp,?_⟩
  intro n
  constructor
  · intro h
    have e : mul x (n%a)=0 := by
      have t := congrArg (mul x) (Nat.div_add_mod n a)
      rwa [mul_add,z,zero_add,h] at t
    apply Nat.dvd_of_mod_eq_zero
    by_cases pos : 0<n%a
    · have := mn (n%a) ⟨pos,e⟩; have := Nat.mod_lt n hp;omega
    omega
  rintro ⟨k,rfl⟩;exact z k

theorem Period.distinct (p : Period x a) : Distinct x a := by
  have h (i j : Nat) (ij : i<j) (le : j<a) (e : mul x i=mul x j) : False := by
    have z : mul x (j-i)=0 := by
      apply cancel (mul x i)
      rw [←mul_add,Nat.add_sub_of_le (by omega),rightZero,e]
    have := Nat.le_of_dvd (show 0<j-i by omega) ((p.2 _).mp z)
    omega
  intro i j hi hj e
  rcases Nat.lt_trichotomy i j with f|f|f
  · exact (h i j f hj e).elim
  · exact f
  exact (h j i f hi e.symm).elim

theorem Period.bound (p : Period x a) : a≤(Group.elems (G:=G)).length := by
  have h := Slope.imageLower (mul x) a
    (fun i j ij hj e => Nat.ne_of_lt ij (p.distinct _ _ (by omega) hj e))
  exact Nat.le_trans h (UniqueSum.bound _)

theorem Period.part (p : Period x a) (h : m∣a) : ∃ z : G, Period z m := by
  obtain ⟨k,hk⟩ := h
  have := p.1
  have hp : 0<k := by by_cases g : k=0; · rw [g,Nat.mul_zero] at hk;omega
                      omega
  have hm : 0<m := by by_cases g : m=0; · rw [g,Nat.zero_mul] at hk;omega
                      omega
  refine ⟨mul x k,hm,?_⟩
  intro n
  rw [timesMul,p.2,hk,Nat.mul_comm m k]
  exact ⟨Nat.dvd_of_mul_dvd_mul_left hp,Nat.mul_dvd_mul_left _⟩

theorem Period.both (p : Period x a) (q : Period y b) (h : Nat.gcd a b=1) :
    Period (x+y) (a*b) := by
  have key {x y : G} {a b : Nat} (p : Period x a) (q : Period y b) (h : Nat.gcd a b=1)
      {t : Nat} (z : mul (x+y) t=0) : a∣t := by
    apply cancelDiv h
    apply (p.2 _).mp
    have u : mul y (t*b)=0 := (q.2 _).mpr (Nat.dvd_mul_left _ _)
    have e := congrArg (fun v => mul v b) z
    dsimp only at e
    rwa [timesMul,timesSum,u,rightZero,timesZero] at e
  refine ⟨Nat.mul_pos p.1 q.1,?_⟩
  intro t
  constructor
  · intro z
    have v := key q p (by rwa [Nat.gcd_comm]) (t:=t) (by rwa [add_comm])
    obtain ⟨i,rfl⟩ := v
    have a' := key p q h z
    rw [Nat.mul_comm b i] at a'
    rw [Nat.mul_comm a b]; exact Nat.mul_dvd_mul_left _ (cancelDiv h a')
  intro z
  rw [timesSum,(p.2 _).mpr (Nat.dvd_trans (Nat.dvd_mul_right _ _) z),
    (q.2 _).mpr (Nat.dvd_trans (Nat.dvd_mul_left _ _) z),zero_add]
#print axioms Period.both
def Exponent (G : Type) [Group G] (a : Nat) :=
  0<a ∧ Kills G a ∧ ∀ b, Kills G b → a∣b

theorem periodMax (G : Type) [Group G] :
    ∃ a, Exponent G a ∧ ∃ x : G, Period x a := by
  obtain ⟨n,h⟩ := periodExists (0:G)
  obtain ⟨a,⟨x,p⟩,mx⟩ := natMaximum (fun i => ∃ y : G, Period y i) (Group.elems (G:=G)).length
    (by rintro i ⟨_,hi⟩;exact hi.bound) ⟨n,0,h⟩
  refine ⟨a,⟨p.1,?_,fun b k => (p.2 b).mp (k x)⟩,x,p⟩
  intro y
  obtain ⟨b,q⟩ := periodExists y
  obtain ⟨u,v,j,hu,hv,g,e,jp,d⟩ := twoFactors p.1 q.1
  obtain ⟨r,f⟩ := p.part hu
  obtain ⟨s,m⟩ := q.part hv
  have t := mx _ ⟨_,f.both m g⟩
  rw [e] at t
  have o : j≤1 := Nat.le_of_mul_le_mul_left (by rwa [Nat.mul_one]) p.1
  exact (q.2 _).mpr (d (by omega))

theorem Exponent.element (p : Exponent G a) : ∃ x : G, Period x a := by
  obtain ⟨b,q,x,h⟩ := periodMax G
  rw [Nat.dvd_antisymm (p.2.2 b q.2.1) (q.2.2 a p.2.1)]
  exact ⟨x,h⟩
#print axioms periodMax
#print axioms Exponent.element
end RegisterLimit
