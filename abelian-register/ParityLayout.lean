import ParityProduct
namespace RegisterLimit
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero cancel)
open Slope (mul mul_add cancelR delta delta_spec delta_eq)
variable {G : Type} [Group G] {S : G → Prop} {u j k : Nat} {g x y : G}
variable {r l w : List (Nat → G)} {N E n D : Nat} {f : Nat → G}

open WordSum (Free ray)
open WordSum.Mixed (total sums valid bottom)
variable {p a : List G} {t M : Nat}

variable {F : G → Bool} {H : Type} [Group H] {m : Nat}

local instance packedLanes (G H : Type) [Group G] [Group H] : Group (G×H) := productGroup G H
variable {w : List (G×H)} {z : G×H} {Q : G×H → Bool}

structure Device where
  carrier : Type
  group : Group carrier

def lane (b : Nat) : Device :=
  ⟨Fin (2^b),RegisterBridge.cyclicGroup (2^b)⟩

def connect (a b : Device) : Device :=
  ⟨a.carrier×b.carrier,@productGroup a.carrier b.carrier a.group b.group⟩

def layout : List Nat → Device
  | [] => lane 0
  | b::l => connect (lane b) (layout l)

def slots (L : List Nat) := (L.map (fun b => 2^b-1)).sum

def Certified (a : Device) (k : Nat) : Prop :=
  @ParityCap a.carrier a.group k ∧ @Achieves a.carrier a.group k 1 0

theorem oneLane (b : Nat) : Certified (lane b) (2^b-1) := by
  letI : Group (Fin (2^b)) := RegisterBridge.cyclicGroup (2^b)
  have p := cyclicExp (2^b)
  let d := Fin.ofNat' (2^b) 1
  change ParityCap (Fin (2^b)) (2^b-1) ∧ Achieves (Fin (2^b)) (2^b-1) 1 0
  refine ⟨parityCycle (g:=d) ?_ (p.2.1 d),exactBits p⟩
  intro x
  refine ⟨x.val,Fin.ext ?_⟩
  unfold d
  rw [cycTimes,Fin.val_ofNat',Nat.mod_mul_mod,Nat.one_mul,Nat.mod_eq_of_lt x.isLt]

theorem connectCert {a b : Device} (l : Certified a k) (r : Certified b m) :
    Certified (connect a b) (k+m) := by
  letI : Group a.carrier := a.group
  letI : Group b.carrier := b.group
  exact ⟨l.1.prod r.1,l.2.join r.2⟩

theorem layoutCert (L : List Nat) : Certified (layout L) (slots L) := by
  induction L with
  | nil => exact oneLane 0
  | cons b l ih => exact connectCert (oneLane b) ih

def LaneWorks (L : List Nat) (t N D : Nat) :=
  @Achieves (layout L).carrier (layout L).group t N D

theorem laneExact (L : List Nat) (many : slots L≤t) :
    LaneWorks L t N D ↔ N*t≤2*D+slack N*slots L := by
  letI : Group (layout L).carrier := (layout L).group
  have h := layoutCert L
  exact denseExact h.1.free h.2 many
#print axioms layoutCert
#print axioms laneExact
end RegisterLimit
