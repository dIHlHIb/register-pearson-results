import ExponentOrder
import BankJoin
namespace RegisterLimit
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero cancel)
open Slope (mul mul_add cancelR delta delta_spec delta_eq)
variable {G : Type} [Group G] {S : G → Prop} {u j k : Nat} {g x y : G}
open RegisterLower (Code Fits msg accum)
open Counting (count)
variable {t h N E D : Nat} {v c : Int} {s : List Int}

def rowCode (h : Nat) (c : Int) (x : Nat) := min (x/h) c.toNat

theorem encodeOne {i : Nat} (hi : i≤N) (hp : 1≤h) (hc : 0≤c) :
    (rowCode h c i:Int)≤c ∧ rowCode h c i*h≤i ∧
      (i:Int) ≤ ((rowCode h c i*h:Nat):Int)+price N h c := by
  have a : rowCode h c i*h≤i := Nat.le_trans
    (Nat.mul_le_mul_right h (Nat.min_le_left _ _)) (Nat.div_mul_le_self _ _)
  refine ⟨by unfold rowCode;omega,a,?_⟩
  unfold rowCode price
  by_cases j : i/h≤c.toNat
  · rw [Nat.min_eq_left j,Nat.mul_comm]
    have := Nat.div_add_mod i h;have := Nat.mod_lt i hp
    omega
  rw [Nat.min_eq_right (by omega),Int.natCast_mul,Int.toNat_of_nonneg hc]
  omega

def enc (g : G) (h : Nat) : List Int → Code G
  | [] => fun _ _ => 0
  | c::s => fun i x => if i=s.length then mul g (rowCode h c x) else enc g h s i x

theorem encMsg (g : G) (h : Nat) (s : List Int) (c : Int) (x : Nat → Nat) :
    msg (c::s).length (enc g h (c::s)) x =
      mul g (rowCode h c (x s.length)) + msg s.length (enc g h s) x := by
  have w (k : Nat) (e : k≤s.length) :
      msg k (enc g h (c::s)) x=msg k (enc g h s) x := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change enc g h (c::s) k (x k)+msg k _ x = _ + msg k _ x
      rw [ih (by omega),enc];simp only [if_neg (by omega : k≠s.length)]
  change enc g h (c::s) s.length (x s.length)+msg s.length _ x = _
  rw [w _ (by omega),enc];simp

theorem encodeAll (g : G) (hp : 1≤h) (good : ∀ i∈s, 0≤i)
    (x : Nat → Nat) (f : Fits s.length N x) :
    ∃ z : Nat, (z:Int)≤s.sum ∧ msg s.length (enc g h s) x=mul g z ∧
      z*h≤count s.length x ∧ (count s.length x:Int)≤((z*h:Nat):Int)+cost N h s := by
  induction s with
  | nil => exact ⟨0,by simp,rfl,by simp,by simp [cost,count]⟩
  | cons c s ih =>
    obtain ⟨z,le,m,l,u⟩ := ih (fun i hi => good i (by simp [hi])) (fun i hi => f i (by simp;omega))
    obtain ⟨cap,a,b⟩ := encodeOne (f s.length (by simp)) hp (good c (by simp))
    refine ⟨rowCode h c (x s.length)+z,by rw [List.sum_cons];omega,?_,?_,?_⟩
    · rw [encMsg,m,mul_add]
    · rw [List.length_cons,count,Nat.add_mul];omega
    rw [List.length_cons,count,Nat.add_mul,costHead];omega

noncomputable def readout (g : G) (E : Nat) (y : G) : Nat := by
  classical
  exact if w : ∃ i, i<E ∧ mul g i=y then w.choose else 0

theorem readoutOk (p : Period g E) (e : k<E) : readout g E (mul g k)=k := by
  have w : ∃ i, i<E ∧ mul g i=mul g k := ⟨k,e,rfl⟩
  rw [readout,dif_pos w]
  exact p.distinct _ _ w.choose_spec.1 e w.choose_spec.2

theorem registerUpper (p : Exponent G E) (q : Plan N t (E-1) ((2*D:Nat):Int)) :
    ∃ (e : Code G) (d : G → Nat), Register.Works t N D e d := by
  obtain ⟨g,hg⟩ := p.element
  obtain ⟨h,s,hp,_,rfl,good,bound,c⟩ := q
  refine ⟨enc g h s,fun y => readout g E y*h+D,?_⟩
  intro x f
  obtain ⟨z,le,m,l,u⟩ := encodeAll g hp good x f
  have := p.1
  dsimp only
  rw [m,readoutOk hg (by omega : z<E)]
  omega

#print axioms encodeAll
#print axioms registerUpper
end RegisterLimit
