import MidSplit
namespace RegisterLimit
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero cancel)
open Slope (mul mul_add cancelR delta delta_spec delta_eq)
variable {G : Type} [Group G] {S : G → Prop} {u j k : Nat} {g x y : G}
variable {r l w : List (Nat → G)} {N E n D : Nat} {f : Nat → G}

open WordSum (Free ray)
open WordSum.Mixed (total sums valid bottom)
variable {p a : List G} {t M : Nat}

open RegisterLower (Code Fits msg accum)
open Counting (count)
variable {B : Nat}

def splitBit (N : Nat) (x : Nat) := if slack N≤x then 1 else 0

theorem splitFit {x : Nat} (h : x≤N) :
    slack N*splitBit N x≤x ∧ x+slack N≤slack N*splitBit N x+N := by
  unfold splitBit
  split <;> simp only [Nat.mul_one,Nat.mul_zero] <;> unfold slack at * <;> omega

theorem splitCost {x : Nat → Nat} (h : Fits t N x) (k : Nat) :
    slack N*count (min k t) (fun i => splitBit N (x i))≤count t x ∧
    count t x+slack N*(min k t)≤slack N*count (min k t) (fun i => splitBit N (x i))+N*t := by
  induction t with
  | zero => simp [count]
  | succ t ih =>
    have g := ih (fun i hi => h i (by omega))
    have f := h t (by omega)
    have a := splitFit f
    by_cases j : k≤t
    · rw [Nat.min_eq_left j] at g
      rw [Nat.min_eq_left (by omega : k≤t+1),count,Nat.mul_succ];omega
    rw [Nat.min_eq_right (by omega : t≤k)] at g
    rw [Nat.min_eq_right (by omega : t+1≤k),count,count,Nat.mul_add,Nat.mul_succ,Nat.mul_succ];omega

def splitCode (N k : Nat) (e : Code G) : Code G :=
  fun i x => if i<k then e i (splitBit N x) else 0

theorem splitRead (N k : Nat) (e : Code G) (x : Nat → Nat) :
    msg t (splitCode N k e) x=msg (min k t) e (fun i => splitBit N (x i)) := by
  induction t with
  | zero => simp [msg,accum]
  | succ t ih =>
    change (if t<k then e t (splitBit N (x t)) else 0)+msg t (splitCode N k e) x=_
    rw [ih]
    by_cases j : t<k
    · rw [if_pos j,Nat.min_eq_right (by omega : t≤k),Nat.min_eq_right j];rfl
    rw [if_neg j,zero_add,Nat.min_eq_left (by omega : k≤t),Nat.min_eq_left (by omega : k≤t+1)]


theorem liftBits (b : Achieves G k 1 0) (many : k≤t)
    (cost : N*t≤2*D+slack N*k) : Achieves G t N D := by
  obtain ⟨e,d,p⟩ := b
  refine ⟨splitCode N k e,fun z => slack N*d z+D,?_⟩
  intro x hx
  let y := fun i => splitBit N (x i)
  have j : Fits k 1 y := by
    intro i _
    unfold y splitBit
    split <;> omega
  have u := p y j
  have eq : d (msg k e y) = count k y := by omega
  have v := splitCost hx k
  rw [Nat.min_eq_left many] at v
  rw [splitRead,Nat.min_eq_left many]
  change _ ≤ slack N*d (msg k e y)+D+D ∧ slack N*d (msg k e y)+D≤_
  rw [eq];unfold y;omega

theorem denseExact (d : DavenportLE G (k+1)) (b : Achieves G k 1 0) (many : k≤t) :
    Achieves G t N D ↔ N*t≤2*D+slack N*k :=
  ⟨fun h => by simpa using davenportBound d h, liftBits b many⟩

theorem statesExact (mp : 0<M) (many : M≤t+1) :
    Register.Feasible t N D M ↔ N*t≤2*D+slack N*(M-1) := by
  constructor
  · rintro ⟨G,g,rfl,e,d,o⟩
    exact davenportBound (davenportSize G) (t:=t) (N:=N) (D:=D) ⟨e,d,o⟩
  intro cost
  letI : NeZero M := ⟨by omega⟩
  letI : Group (Fin M) := RegisterBridge.cyclicGroup M
  exact ⟨_,inferInstance,RegisterBridge.order M,liftBits (exactBits (cyclicExp M)) (by omega) cost⟩
#print axioms liftBits
#print axioms denseExact
#print axioms statesExact
end RegisterLimit
