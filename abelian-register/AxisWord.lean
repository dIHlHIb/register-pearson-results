import AxisLoad
namespace RegisterLimit
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero cancel)
open Slope (mul mul_add cancelR delta delta_spec delta_eq)
variable {G : Type} [Group G] {S : G → Prop} {u j k : Nat} {g x y : G}

inductive Track (S : G → Prop) (q : G → Int) : G → Int → Prop
  | nil : Track S q 0 0
  | cons {x y : G} {z : Int} : S x → Track S q y z → Track S q (x+y) (q x+z)

variable {q : G → Int} {a b : Int} {l : List G}

theorem Track.one (h : S x) : Track S q x (q x) := by
  simpa only [rightZero,Int.add_zero] using Track.cons (q:=q) h Track.nil
theorem Track.join (e : Track S q x a) (f : Track S q y b) :
    Track S q (x+y) (a+b) := by
  induction e with
  | nil => simpa only [zero_add,Int.zero_add]
  | cons hx _ ih => rw [add_assoc,Int.add_assoc]; exact .cons hx ih
theorem Track.opp (s : Centered S) (r : ∀ x, S x → q (-x)= -q x) (e : Track S q x a) :
    Track S q (-x) (-a) := by
  induction e with
  | nil => rw [oppZero,Int.neg_zero]; exact .nil
  | cons hx _ ih =>
    rw [oppSum,Int.neg_add,←r _ hx]
    exact .cons (s.2 _ hx) ih

theorem Track.times (s : Centered S) (r : ∀ x, S x → q (-x)= -q x)
    (e : Track S q x a) (z : Int) : Track S q (shift x z) (z*a) := by
  have t (n : Nat) : Track S q (mul x n) (n*a) := by
    induction n with
    | zero => rw [Int.natCast_zero,Int.zero_mul]; exact .nil
    | succ n ih =>
      rw [Int.natCast_succ,Int.add_mul,Int.one_mul,Int.add_comm]
      exact e.join ih
  cases z with
  | ofNat n => change Track S q (shift x n) ((n:Int)*a); rw [shiftN]; exact t n
  | negSucc n =>
    rw [Int.negSucc_eq,← Int.natCast_succ,shiftNeg,Int.neg_mul,shiftN]
    exact (t _).opp s r

namespace Net
local notation "P" => dest g l u
local notation "D" => num g l u
local notation "Q" => load g l u

variable (p : Net S g u l)
include p
theorem letter (h : S x) : Ball S u x :=
  Ball.mono p.sym p.pos (Ball.single h)

theorem atOrigin : Q 0=0 := by
  have e := p.propagate (p.letter p.sym.1) p.base p.base (z:=0) (by simp)
    (by rw [shift0])
  rw [Int.mul_zero] at e
  omega
theorem onAxis : Q g=l.length := by
  have e := p.propagate (p.letter p.axis.1) p.base p.base (z:=1)
    (by have := p.pos; omega) (by rw [shift1,rightZero,zero_add])
  rw [Int.mul_one] at e; omega

theorem odd (x : G) (hx : S x) : Q (-x)= -Q x := by
  obtain ⟨v,hv,z,hz,e⟩ := p.extend (p.letter hx) (by omega)
  have a := p.propagate (p.letter hx) p.base hv (z:=z) (by omega) (by rw [rightZero,e])
  have b := p.propagate (p.letter (p.sym.2 _ hx)) hv p.base (z:= -z) (by omega) (by
    apply cancelR _ _ (shift g z)
    rw [add_assoc,←e,neg_add,zero_add,shiftNeg,neg_add])
  rw [Int.mul_neg] at b
  omega

theorem walk (e : Track S Q x a) :
    ∃ v∈l, ∃ z : Int, x=v+shift g z ∧ a=Q v+l.length*z := by
  induction e with
  | nil => exact ⟨0,p.base,0,by rw [shift0,zero_add],by rw [p.atOrigin,Int.mul_zero,Int.add_zero]⟩
  | @cons s y t hs _ ih =>
    obtain ⟨v,hv,z,hz,e⟩ := ih
    obtain ⟨w,hw,b,hb,f⟩ := p.extend ((p.letter hs).add (p.fit _ hv)) (by omega)
    have := p.propagate (p.letter hs) hv hw (z:=b) (by omega) f
    exact ⟨w,hw,b+z,by rw [hz,←add_assoc,f,add_assoc,shiftAdd],by rw [Int.mul_add];omega⟩

theorem shortWord (e : Track S Q x a) (small : a.natAbs≤2*(l.length*(3*u))) :
    Ball S (20*u) x := by
  obtain ⟨v,hv,z,eq,eq'⟩ := p.walk e
  have b := p.loadBound (p.fit _ hv)
  have t : ((l.length:Int)*z).natAbs≤l.length*(9*u) := by
    rw [show 9*u=3*u+3*u+3*u by omega, Nat.mul_add,Nat.mul_add]
    omega
  rw [Int.natAbs_mul] at t
  have c := Nat.le_of_mul_le_mul_left t (List.length_pos_of_mem p.base)
  rw [eq]
  exact Ball.mono p.sym (by omega) ((p.fit _ hv).add (Ball.shiftMem p.sym p.axis.1 z))
end Net
#print axioms Net.shortWord
end RegisterLimit
