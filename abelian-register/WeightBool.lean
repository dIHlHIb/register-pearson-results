import FlagLift
namespace RegisterLimit.Weighted
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero cancel)
open Slope (mul mul_add delta delta_eq delta_spec)
variable {G : Type} [Group G] {g h x : G} {F Q : G → Bool} {j k m n w b r : Nat}

abbrev V (G : Type) := G → Bool
def nilV : V G := fun _ => false
def plusV (F Q : V G) : V G := fun x => xor (F x) (Q x)
def tr (a : G) (F : V G) : V G := fun x => F (x+a)
def dr (g : G) (F : V G) : V G := plusV F (tr g F)
def powD (g : G) : Nat → V G → V G
  | 0, F => F
  | i+1, F => dr g (powD g i F)

section
omit [Group G]
theorem vcomm (F Q : V G) : plusV F Q=plusV Q F := by
  funext x; exact Bool.xor_comm _ _
theorem vassoc (F Q R : V G) : plusV (plusV F Q) R=plusV F (plusV Q R) := by
  funext x; exact Bool.xor_assoc _ _ _
@[simp] theorem cancelV (F : V G) : plusV F F=nilV := by
  funext x; exact Bool.xor_self _
@[simp] theorem vn (F : V G) : plusV F nilV=F := by funext x; simp [plusV,nilV]
@[simp] theorem nv (F : V G) : plusV nilV F=F := by rw [vcomm,vn]
theorem vshuffle (F Q R S : V G) : plusV (plusV F Q) (plusV R S)=plusV (plusV F R) (plusV Q S) := by
  rw [vassoc,←vassoc Q,vcomm Q R,vassoc R Q,←vassoc]
theorem ladder (F Q : V G) : plusV (plusV F Q) Q=F := by rw [vassoc,cancelV,vn]
theorem eqV {F Q : V G} (e : plusV F Q=nilV) : F=Q := by rw [←ladder F Q,e,nv]

end
structure Lin (T : V G → V G) : Prop where
  add : ∀ F Q, T (plusV F Q)=plusV (T F) (T Q)
  move : ∀ a F, T (tr a F)=tr a (T F)
variable {T U : V G → V G}
theorem Lin.base (p : Lin T) : T nilV=nilV := by
  rw [←cancelV (nilV : V G),p.add,cancelV,cancelV]
theorem Lin.step (p : Lin T) (g : G) (F : V G) : T (dr g F)=dr g (T F) := by
  rw [dr,p.add,p.move];rfl
theorem Lin.pow (p : Lin T) (g : G) (i : Nat) (F : V G) :
    T (powD g i F)=powD g i (T F) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [powD,p.step,ih,powD]
theorem Lin.plus (p : Lin T) (q : Lin U) : Lin (fun F => plusV (T F) (U F)) := by
  constructor
  · intro F Q; rw [p.add,q.add,vshuffle]
  · intro a F; rw [p.move,q.move];rfl
theorem Lin.comp (p : Lin T) (q : Lin U) : Lin (fun F => T (U F)) :=
  ⟨fun _ _ => by rw [q.add,p.add],fun _ _ => by rw [q.move,p.move]⟩
theorem trLin (g : G) : Lin (tr g) := by
  refine ⟨fun _ _ => rfl,?_⟩
  intro a F; funext x; rw [tr,tr,tr,tr,add_assoc,add_comm g,←add_assoc]
theorem idLin : Lin (fun F : V G => F) := ⟨fun _ _ => rfl,fun _ _ => rfl⟩
theorem drLin (g : G) : Lin (dr g) := idLin.plus (trLin g)
theorem powLin (g : G) (i : Nat) : Lin (powD g i) := by
  induction i with
  | zero => exact idLin
  | succ i ih => exact (drLin g).comp ih

theorem power (g : G) (i j : Nat) (F : V G) :
    powD g (i+j) F=powD g j (powD g i F) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.add_succ,powD,ih,powD]

theorem kill (zero : powD g j F=nilV) (le : j≤k) : powD g k F=nilV := by
  rw [←Nat.add_sub_of_le le,power,zero,(powLin _ _).base]
theorem twice (e : h+h=0) (F : V G) : dr h (dr h F)=nilV := by
  have eq : tr h (tr h F)=F := by funext x; simp [tr,add_assoc,e,rightZero]
  unfold dr
  rw [(trLin h).add,eq,vcomm (tr h F),cancelV]

def Axes (g h : G) := ∀ y : G, ∃ i, y=mul g i ∨ y=mul g i+h

end RegisterLimit.Weighted
