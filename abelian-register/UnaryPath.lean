import ParityLayout
namespace RegisterLimit
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero cancel)
open Slope (mul mul_add cancelR delta delta_spec delta_eq)
variable {G : Type} [Group G] {S : G → Prop} {u j k : Nat} {g x y : G}
variable {r l w : List (Nat → G)} {N E n D : Nat} {f : Nat → G}

open RegisterLower (Code msg accum Fits extend extend_msg)
open Counting (count)
variable {t m : Nat}

def splice (k : Nat) (x y : Nat → Nat) (i : Nat) := if i<k then x i else y (i-k)

theorem spliceFit {x y : Nat → Nat} (a : Fits k 1 x) (b : Fits m 1 y) :
    Fits (k+m) 1 (splice k x y) := by
  intro i h
  unfold splice
  split
  · exact a i (by omega)
  exact b _ (by omega)

theorem spliceCount (x y : Nat → Nat) (k m : Nat) :
    count (k+m) (splice k x y)=count k x+count m y := by
  have e (n : Nat) (h : n≤k) : count n (splice k x y)=count n x := by
    induction n with
    | zero => rfl
    | succ n ih => rw [count,count,ih (by omega),splice,if_pos (by omega : n<k)]
  induction m with
  | zero => exact e k (Nat.le_refl k)
  | succ m ih =>
    rw [Nat.add_succ,count,ih,count,Nat.add_assoc,splice,if_neg (by omega : ¬k+m<k),
      Nat.add_sub_cancel_left]

theorem spliceMsg (e : Code G) (x y : Nat → Nat) (k m : Nat) :
    msg (k+m) e (splice k x y)=msg m (fun i => e (k+i)) y+msg k e x := by
  have s (n : Nat) (h : n≤k) : msg n e (splice k x y)=msg n e x := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change e n (splice k x y n)+msg n e (splice k x y)=e n (x n)+msg n e x
      rw [ih (by omega),show splice k x y n=x n by simp [splice,show n<k by omega]]
  induction m with
  | zero => exact (s k (Nat.le_refl _)).trans (zero_add _).symm
  | succ m ih =>
    rw [Nat.add_succ]
    change e (k+m) (splice k x y (k+m))+msg (k+m) e (splice k x y)=
      e (k+m) (y m)+msg m (fun i => e (k+i)) y+msg k e x
    rw [ih,add_assoc,show splice k x y (k+m)=y m by unfold splice;rw [if_neg (by omega : ¬k+m<k),Nat.add_sub_cancel_left]]

def unary (x i : Nat) := if i<x then 1 else 0

theorem unaryCount (x m : Nat) : count m (unary x)=min x m := by
  induction m with
  | zero => simp [count]
  | succ n ih => rw [count,ih,unary];split <;> omega


theorem unaryPath (e : Code G) (t N k : Nat) (norm : ∀ i, e i 0=0) :
    ∃ f : Code G, ∀ x, Fits t N x → ∃ y, Fits k 1 y ∧ msg t f x=msg k e y ∧
      count k y≤count t x ∧ count t x≤count k y+(N*t-k) := by
  induction t generalizing k with
  | zero =>
    refine ⟨fun _ _ => 0,fun x _ => ⟨fun _ => 0,fun _ _ => Nat.zero_le _,?_,?_,?_⟩⟩
    · have z : msg k e (fun _ => 0)=0 := by
        induction k with
        | zero => rfl
        | succ i ih =>
          change e i 0+msg i e (fun _ => 0)=_
          rw [ih,rightZero]
          exact norm i
      exact z.symm
    · rw [Counting.const];simp [count]
    simp [count]
  | succ t ih =>
    let m := min N k
    let a := k-m
    have len : a+m=k := by unfold a m;omega
    obtain ⟨f,h⟩ := ih a
    let g (x : Nat) := msg m (fun i => e (a+i)) (unary x)
    refine ⟨fun i => if i=t then g else f i,?_⟩
    intro x hx
    have u := hx t (by omega)
    obtain ⟨y,r,p,l,b⟩ := h x (fun j hj => hx j (by omega))
    have cut (j : Nat) (le : j≤t) :
        msg j (fun i => if i=t then g else f i) x=msg j f x := by
      induction j with
      | zero => rfl
      | succ i ih =>
        change (if i=t then g else f i) (x i)+msg i _ x=f i (x i)+msg i f x
        rw [ih (by omega),if_neg (by omega : i≠t)]
    refine ⟨splice a y (unary (x t)),?_,?_,?_,?_⟩
    · rw [←len];exact spliceFit r (by intro i _;unfold unary;split <;> omega)
    · rw [←len,spliceMsg]
      change (if t=t then g else f t) (x t)+msg t _ x=_
      rw [if_pos rfl,cut _ (by omega),p]
    · rw [←len,spliceCount,unaryCount,count];omega
    rw [←len,spliceCount,unaryCount,count,Nat.mul_succ]
    unfold a m at *;omega


theorem offsetTable (e : Code G) (k : Nat) (x : Nat → Nat) :
    msg k (fun i => value (e i)) x+msg k e (fun _ => 0)=msg k e x := by
  induction k with
  | zero => exact zero_add _
  | succ i ih =>
    change value (e i) (x i)+msg i (fun j => value (e j)) x+
      (e i 0+msg i e (fun _ => 0))=e i (x i)+msg i e x
    rw [shuffle,value,delta_spec,ih]

theorem liftUnary (b : Achieves G k 1 0) (h : N*t≤2*D+k) : Achieves G t N D := by
  obtain ⟨e,d,p⟩ := b
  obtain ⟨f,a⟩ := unaryPath (fun i => value (e i)) t N k (fun _ => baseValue _)
  refine ⟨f,fun z => d (z+msg k e (fun _ => 0))+D,?_⟩
  intro x hx
  obtain ⟨y,m,s,u,v⟩ := a x hx
  have := p y m
  dsimp only
  rw [s,offsetTable]
  omega

theorem smallSymbols (L : List Nat) (pos : 1≤N) (le : N≤2) :
    LaneWorks L t N D ↔ N*t≤2*D+slots L := by
  letI : Group (layout L).carrier := (layout L).group
  have h := layoutCert L
  refine ⟨fun o => ?_,liftUnary h.2⟩
  have g := davenportBound h.1.free o
  rwa [show slack N=1 by unfold slack;omega,Nat.one_mul,Nat.add_sub_cancel] at g
#print axioms unaryPath
#print axioms liftUnary
#print axioms smallSymbols

end RegisterLimit
