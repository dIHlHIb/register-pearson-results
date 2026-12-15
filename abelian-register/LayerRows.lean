import WeightBest
namespace RegisterLimit.Weighted
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero cancel)
open Slope (mul mul_add delta delta_eq delta_spec)
variable {G : Type} [Group G] {g h x : G} {F Q : G → Bool} {j k m n w b r : Nat}

open RegisterLower (Code msg Fits)
open Counting (count)
variable {N t : Nat} {cap : Nat → Nat}

def Reads (G : Type) [Group G] (t : Nat) (cap : Nat → Nat) :=
  ∃ (f : Code G) (d : G → Nat), ∀ x, (∀ i, i<t → x i≤cap i) → d (msg t f x)=count t x

theorem slotRead (bits : Achieves G k 1 0) (room : count t cap≤k) :
    Reads G t cap := by
  have eq : Achieves G (count t cap) 1 0 := liftUnary bits (by omega)
  obtain ⟨e,d,q⟩ := eq
  suffices ∃ f : Code G, ∀ x, (∀ i, i<t → x i≤cap i) →
      ∃ y, Fits (count t cap) 1 y ∧ msg t f x=msg (count t cap) e y ∧
        count t x=count (count t cap) y by
    obtain ⟨f,p⟩ := this
    refine ⟨f,d,?_⟩
    intro x h
    obtain ⟨y,m,u,v⟩ := p x h
    have a := q y m
    rw [u,v];omega
  clear q room bits
  induction t with
  | zero => exact ⟨fun _ _ => 0,fun x _ => ⟨x,by simp [Fits,count],rfl,rfl⟩⟩
  | succ t ih =>
    obtain ⟨f,ok⟩ := ih
    let d (x : Nat) := msg (cap t) (fun i => e (count t cap+i)) (unary x)
    let F (i : Nat) := if i=t then d else f i
    have cut (j : Nat) (le : j≤t) (x) : msg j F x=msg j f x := by
      induction j with
      | zero => rfl
      | succ i ih =>
        change F i (x i)+msg i F x=f i (x i)+msg i f x
        rw [ih (by omega),show F i=f i by unfold F;rw [if_neg (by omega : i≠t)]]
    refine ⟨F,?_⟩
    intro x h
    have u := h t (by omega)
    obtain ⟨y,m,a,b⟩ := ok x (fun i j => h i (by omega))
    refine ⟨splice (count t cap) y (unary (x t)),?_,?_,?_⟩
    · rw [count];exact spliceFit m (by intro i _;unfold unary;split <;> omega)
    · rw [count,spliceMsg]
      change F t (x t)+msg t F x=_
      rw [cut _ (by omega),a,show F t=d by simp [F]]
    rw [count,count,spliceCount,unaryCount,b,Nat.min_eq_left u]

def coarse (u a x : Nat) := min (x/u) a
def fine (u v a b x : Nat) := min ((x-u*coarse u a x)/v) b
def FitsRow (N u v a b R : Nat) := v≤R+1 ∧ u≤v*b+R+1 ∧ N≤u*a+v*b+R

theorem digitBounds {u v a b R x : Nat} (hu : 0<u) (hv : 0<v)
    (ok : FitsRow N u v a b R) (hx : x≤N) :
    u*coarse u a x+v*fine u v a b x≤x ∧
    x≤u*coarse u a x+v*fine u v a b x+R := by
  obtain ⟨f,j,l⟩ := ok
  let y := x-u*coarse u a x
  have low : u*coarse u a x≤x := by
    have := Nat.mul_le_mul_left u (Nat.min_le_left (x/u) a)
    have := Nat.div_add_mod x u
    unfold coarse;omega
  have high : y≤v*b+R := by
    unfold y coarse
    by_cases less : x/u≤a
    · rw [Nat.min_eq_left less]
      have := Nat.div_add_mod x u
      have := Nat.mod_lt x hu;omega
    rw [Nat.min_eq_right (by omega : a≤x/u)];omega
  have m := Nat.div_add_mod y v
  have := Nat.mod_lt y hv
  have split : v*min (y/v) b≤y ∧ y≤v*min (y/v) b+R := by
    by_cases o : y/v≤b
    · rw [Nat.min_eq_left o];omega
    rw [Nat.min_eq_right (by omega : b≤y/v)]
    have := Nat.mul_le_mul_left v (show b≤y/v by omega)
    omega
  unfold fine;unfold y at *;omega
#print axioms slotRead
#print axioms digitBounds

end RegisterLimit.Weighted
