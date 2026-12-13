import IntervalExact
namespace IntervalRows
open UniqueSum UniqueSum.Group Slope RegisterLower Counting
variable {G : Type} [Group G] {n t D s g h k : Nat}

theorem period (d : G) :
    ∃ p, 0<p ∧ p≤(Group.elems (G:=G)).length ∧ ∀ j, mul d (j%p)=mul d j := by
  let M := (Group.elems (G:=G)).length
  have hit : ∃ i j, i<j ∧ j<M+1 ∧ mul d i=mul d j := by
    apply Classical.byContradiction
    intro no
    have := Nat.le_trans (imageLower (mul d) (M+1)
      (fun i j lt le same => no ⟨i,j,lt,le,same⟩)) (bound _)
    unfold M at *
    omega
  obtain ⟨i,j,lt,le,eq⟩ := hit
  let p := j-i
  have z : mul d p=0 := by
    apply cancel (mul d i)
    unfold p
    rw [←mul_add,Nat.add_sub_of_le (by omega),rightZero,eq]
  have zero (m : Nat) : mul d (p*m)=0 := by
    induction m with
    | zero => simp [Slope.mul]
    | succ m ih => rw [Nat.mul_succ,mul_add,ih,z,zero_add]
  refine ⟨p,by unfold p; omega,by change p≤M; unfold p; omega,?_⟩
  intro x
  have e := congrArg (mul d) (Nat.mod_add_div x p)
  rwa [mul_add,zero,rightZero] at e

/-- A single common direction in an arbitrary ambient group, with
    independent row origins. The order of the direction may be smaller
    than the group's order. -/
theorem reduce {e : RegisterLower.Code G} {dec : G → Nat}
    (works : Register.Works t n D e dec) (d : G) (a : Nat → IntervalRows.Row)
    (fill : ∀ i, i<t → Filled n (a i))
    (form : ∀ i, i<t → ∀ x, x≤n → e i x=mul d (a i x)+e i 0) :
    ∃ p, p≤(Group.elems (G:=G)).length ∧ Possible t n D p := by
  obtain ⟨p,pos,small,rep⟩ := period d
  refine ⟨p,small,pos,a,fun y => dec (mul d y+msg t e (fun _ => 0)),fill,?_⟩
  intro x hx
  have eq := phaseSum t e d x (fun i => a i (x i)) (fun i hi => form i hi _ (hx i hi))
  have out := works x hx
  rw [eq] at out
  dsimp only
  rw [rep]
  exact out

theorem commonStep {e : RegisterLower.Code G} {dec : G → Nat}
    (works : Register.Works t n D e dec) (d : G) (a : Nat → IntervalRows.Row)
    (fill : ∀ i, i<t → Filled n (a i))
    (form : ∀ i, i<t → ∀ x, x≤n → e i x=mul d (a i x)+e i 0)
    (bias : (g-1)*t≤n*(t/2))
    (hs : 2≤s) (hg : s+1≤g) (rect : n+1=g*s)
    (ceil : (h-1)*(s+1)≤n ∧ n+1≤h*(s+1)) (hp : 0<h) (up : h≤g)
    (space : (Group.elems (G:=G)).length+k≤s*t+1) :
    min ((g-1)*t) ((h-1)*t+s*(g-h)*k)≤2*D := by
  obtain ⟨p,small,model⟩ := reduce works d a fill form
  exact converse model bias hs hg rect ceil hp up (by omega)
#print axioms reduce
#print axioms commonStep
end IntervalRows
