import UnaryPath
namespace RegisterLimit
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero cancel)
open Slope (mul mul_add cancelR delta delta_spec delta_eq)
variable {G : Type} [Group G] {S : G → Prop} {u j k : Nat} {g x y : G}
variable {r l w : List (Nat → G)} {N E n D : Nat} {f : Nat → G}

open RegisterLower (Code msg accum Fits extend extend_msg)
open Counting (count)
variable {t m : Nat}

local instance layoutProd (G H : Type) [Group G] [Group H] : Group (G×H) := productGroup G H
variable {L : List Nat} {a b c d : Nat}

def Shape (L : List Nat) (M E : Nat) :=
  (layout L).group.elems.length=M ∧ @Exponent (layout L).carrier (layout L).group E

theorem layoutSize (L : List Nat) : (layout L).group.elems.length=2^L.sum := by
  induction L with
  | nil => exact RegisterBridge.order (2^0)
  | cons b l ih =>
    letI : Group (layout l).carrier := (layout l).group
    letI : Group (Fin (2^b)) := RegisterBridge.cyclicGroup (2^b)
    change (productGroup (Fin (2^b)) (layout l).carrier).elems.length=_
    rw [prodSize,List.sum_cons,Nat.pow_add]
    have eq : (Group.elems (G:=Fin (2^b))).length=2^b := RegisterBridge.order _
    rw [eq,ih]

theorem laneKill (u : b≤a) : @Kills (lane b).carrier (lane b).group (2^a) := by
  letI : Group (Fin (2^b)) := RegisterBridge.cyclicGroup (2^b)
  change Kills (Fin (2^b)) (2^a)
  intro x
  have h := (cyclicExp (2^b)).2.1 x
  rw [←Nat.sub_add_cancel u,Nat.pow_add,Nat.mul_comm,←timesMul,h,timesZero]

theorem layoutKill (u : ∀ b∈L, b≤a) : @Kills (layout L).carrier (layout L).group (2^a) := by
  induction L with
  | nil => exact laneKill (Nat.zero_le _)
  | cons b l ih =>
    letI : Group (layout l).carrier := (layout l).group
    letI : Group (Fin (2^b)) := RegisterBridge.cyclicGroup (2^b)
    change Kills (Fin (2^b)×(layout l).carrier) (2^a)
    have h : Kills (Fin (2^b)) (2^a) := laneKill (u b (by simp))
    have k : Kills (layout l).carrier (2^a) := ih (fun x m => u x (by simp [m]))
    rintro ⟨x,y⟩
    rw [prodMul,h,k];rfl

theorem firstLane (u : ∀ b∈L, b≤a) : Shape (a::L) (2^(a+L.sum)) (2^a) := by
  letI : Group (layout L).carrier := (layout L).group
  letI : Group (Fin (2^a)) := RegisterBridge.cyclicGroup (2^a)
  refine ⟨by rw [layoutSize,List.sum_cons],?_⟩
  change Exponent (Fin (2^a)×(layout L).carrier) (2^a)
  exact prodExp (cyclicExp _) (layoutKill u)
#print axioms layoutSize
#print axioms firstLane


theorem slotsOne (b : Nat) : slots (List.replicate b 1)=b ∧ (List.replicate b 1).sum=b := by
  induction b with
  | zero => exact ⟨rfl,rfl⟩
  | succ b ih =>
    rw [List.replicate_succ,List.sum_cons,ih.2,
      show slots (1::List.replicate b 1)=1+slots (List.replicate b 1) by rfl,ih.1];omega

theorem shareShape (bp : 0<b) (le : b≤a) :
    Shape [a,b] (2^(a+b)) (2^a) ∧ Shape (a::List.replicate b 1) (2^(a+b)) (2^a) := by
  constructor
  · exact firstLane (by simpa)
  have s := firstLane (a:=a) (L:=List.replicate b 1)
    (by intro x h;simp at h;omega)
  rwa [(slotsOne b).2] at s

def LeastError (L : List Nat) (t N D : Nat) :=
  LaneWorks L t N D ∧ ∀ d, LaneWorks L t N d → D≤d

def lanePrice (L : List Nat) (t N : Nat) := (N*t-slack N*slots L+1)/2

theorem priceOptimal (h : slots L≤t) : LeastError L t N (lanePrice L t N) := by
  unfold lanePrice
  refine ⟨(laneExact L h).mpr (by omega),?_⟩
  intro d q
  have := (laneExact L h).mp q
  omega

theorem exactRounding (many : slots L≤t) (p : LeastError L t N D) :
    N*t≤2*D+slack N*slots L ∧ 2*D+slack N*slots L≤N*t+1 := by
  have h := Nat.mul_le_mul (show slack N≤N by unfold slack;omega) many
  have f := p.2 _ (priceOptimal many).1
  unfold lanePrice at f
  exact ⟨(laneExact L many).mp p.1,by omega⟩
#print axioms priceOptimal
#print axioms shareShape
end RegisterLimit
