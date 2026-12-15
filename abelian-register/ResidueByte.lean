import ResidueBound
namespace RegisterLimit.Weighted
open UniqueSum UniqueSum.Group
open RegisterLower (Code msg)
open Slope (mul delta delta_eq)
local instance large : Group (Fin 1024) := RegisterBridge.cyclicGroup 1024
local instance small : Group (Fin 2) := RegisterBridge.cyclicGroup 2
abbrev Pair10 := Fin 1024 × Fin 2
local instance double : Group Pair10 := productGroup (Fin 1024) (Fin 2)
variable {e : Code Pair10} {dec : Pair10 → Nat} {D t w : Nat}

def mainAxis : Pair10 := (1,0)
def sideAxis : Pair10 := (0,1)
theorem pairAxes : Axes mainAxis sideAxis := by
  rintro ⟨x,y⟩
  refine ⟨x.val,?_⟩
  have a : mul mainAxis x.val=(x,0) := by
    rw [mainAxis,prodMul];apply Prod.ext <;> apply Fin.ext <;>
      simp only [cycTimes,Fin.val_zero,Fin.val_one,Nat.one_mul,Nat.zero_mul,
        Nat.zero_mod,Nat.mod_eq_of_lt x.isLt]
  rw [a]
  have v : y=0 ∨ y=1 := by
    have := y.isLt
    have alt : y.val=0 ∨ y.val=1 := by omega
    rcases alt with h|h
    · left;exact Fin.ext h
    right;exact Fin.ext h
  rcases v with rfl|rfl
  · exact .inl rfl
  right;exact Prod.ext (RegisterLower.rightZero _).symm rfl

def yPair (y : Fin 1024) : Pair10 := (y,0)

theorem low (x y : Fin 1024) (h : x.val%8=y.val%8) :
    ∃ k, mul (mul mainAxis 8) k+yPair y=yPair x := by
  let k := (x.val+1024-y.val)/8
  refine ⟨k,?_⟩
  rw [mainAxis,prodMul,prodMul]
  apply Prod.ext
  · change mul (mul (1:Fin 1024) 8) k+y=x
    apply Fin.ext;rw [Fin.val_add,cycTimes,cycTimes]
    change (8*k%1024+y.val)%1024=x.val
    unfold k;omega
  change mul (mul (0:Fin 2) 8) k+0=0
  rw [RegisterLower.rightZero]
  apply Fin.ext;rw [cycTimes,cycTimes];simp

theorem lowHidden (x y : Pair10) (h : x.1.val%8=y.1.val%8)
    (q : x.2=y.2 ∨ 5≤w) : Hidden mainAxis sideAxis w (delta x y) := by
  obtain ⟨k,a⟩ := low x.1 y.1 h
  have xx : x=yPair x.1+(0,x.2) := Prod.ext (RegisterLower.rightZero _).symm (zero_add _).symm
  have yy : y=yPair y.1+(0,y.2) := Prod.ext (RegisterLower.rightZero _).symm (zero_add _).symm
  refine ⟨k,?_⟩
  by_cases e : x.2=y.2
  · left;rw [delta_eq];exact xx.trans (by rw [e,←a,add_assoc,←yy])
  right
  have r : (0,x.2)=(sideAxis+(0,y.2) : Pair10) := by
    have s : x.2=(1:Fin 2)+y.2 := by
      have alt : ∀ i j : Fin 2, i≠j → i=1+j := by decide
      exact alt _ _ e
    exact Prod.ext rfl s
  refine ⟨q.resolve_left e,?_⟩
  rw [delta_eq];apply xx.trans
  rw [r,←a,add_assoc,add_comm (yPair y.1),add_assoc sideAxis,
    add_comm (0,y.2),←yy,←add_assoc]
#print axioms lowHidden

open Classical
def FailsTest (w : Nat) (f : Nat → Pair10) := ∃ a b, a≤255 ∧ b+52≤a ∧
  (f a).1.val%8=(f b).1.val%8 ∧ ((f a).2=(f b).2 ∨ 5≤w)
noncomputable def failures (w : Nat) (e : Code Pair10) (t : Nat) :=
  Counting.count t (fun i => if FailsTest w (e i) then 1 else 0)

theorem failCount : failures w e t≤misses mainAxis sideAxis w e t := by
  unfold failures
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih =>
    rw [Counting.count,misses]
    have a : FailsTest w (e t) → Allowed mainAxis sideAxis w (e t) 1 := by
      rintro ⟨i,j,p,q,h,l⟩
      exact .inr ⟨by unfold quota;split;omega;split <;> omega,i,j,p,q,lowHidden _ _ h l⟩
    split
    · rename_i l;have := extraBound (a l);omega
    omega

theorem fixedTableBound (p : Register.Works 256 255 D e dec) :
    13036+failures 3 e 256≤2*D ∧ 13016+failures 5 e 256≤2*D := by
  have k : mul mainAxis (2^10)=0 := by
    rw [mainAxis,prodMul]
    apply Prod.ext <;> apply Fin.ext <;> rw [cycTimes] <;> rfl
  have a := markedLower pairAxes (by rfl) k (w:=3) (.inl rfl) p
  have b := markedLower pairAxes (by rfl) k (w:=5) (.inr (.inl rfl)) p
  have := failCount (w:=3) (e:=e) (t:=256)
  have := failCount (w:=5) (e:=e) (t:=256)
  omega
#print axioms fixedTableBound
end RegisterLimit.Weighted
