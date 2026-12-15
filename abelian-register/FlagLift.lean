import FlagRows
namespace RegisterLimit
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero cancel)
open Slope (mul mul_add cancelR delta delta_spec delta_eq)
variable {G : Type} [Group G] {S : G → Prop} {u j k : Nat} {g x y : G}
variable {r l w : List (Nat → G)} {N E n D : Nat} {f : Nat → G}

open RegisterLower (Code msg accum Fits extend extend_msg)
open Counting (count)
variable {t m : Nat}

variable {h c u r B : Nat} {x : Nat → Nat} {H : Type} [Group H]

local instance flagLinks (G H : Type) [Group G] [Group H] : Group (G×H) := productGroup G H

def flagCode (g : G) (e : Code H) (h c u r : Nat) : Code (G×H) :=
  fun i a => (mul g (digit h c u r i a),if i<r then e i (selectBit h c u a) else 0)

theorem flagRead (g : G) (e : Code H) (h c u r t : Nat) (x : Nat → Nat) :
    msg t (flagCode g e h c u r) x=
      (mul g (count t (fun i => digit h c u r i (x i))),
       msg (min r t) e (fun i => selectBit h c u (x i))) := by
  induction t with
  | zero => rw [Nat.min_zero];rfl
  | succ t ih =>
    change flagCode g e h c u r t (x t)+msg t _ x=_
    rw [ih,count,Nat.add_comm,mul_add]
    apply Prod.ext
    · rfl
    change (if t<r then e t (selectBit h c u (x t)) else 0)+
      msg (min r t) e (fun i => selectBit h c u (x i))=msg (min r (t+1)) _ _
    by_cases j : t<r
    · rw [if_pos j,Nat.min_eq_right (by omega : t≤r),Nat.min_eq_right j];rfl
    rw [if_neg j,zero_add,Nat.min_eq_left (by omega : r≤t),Nat.min_eq_left (by omega : r≤t+1)]

theorem flagLift (p : Exponent G E) (bits : Achieves H r 1 0) (active : r≤t)
    (hp : 0<h) (fit : c<2*u) (room : (u-1)*r+c*(t-r)<E)
    (a : h≤B+1) (b : N≤c*h+B) (cost : B*t≤2*D) :
    Achieves (G×H) t N D := by
  obtain ⟨g,j⟩ := p.element
  obtain ⟨e,d,bit⟩ := bits
  refine ⟨flagCode g e h c u r,fun z => (readout g E z.1+u*d z.2)*h+D,?_⟩
  intro x hx
  have s := bit (fun i => selectBit h c u (x i)) (by
    intro i hi;dsimp only;unfold selectBit;split <;> omega)
  have eq := Nat.le_antisymm s.2 s.1
  have v := digitTotal (h:=h) fit x t r
  rw [Nat.min_eq_left active] at v
  have w := capCost hp a b hx
  rw [flagRead,Nat.min_eq_left active]
  dsimp only
  rw [readoutOk j (Nat.lt_of_le_of_lt v.2 room),eq,Nat.add_zero,←v.1]
  omega
#print axioms flagLift


theorem flagLanes {a : Nat} {L : List Nat} (active : r≤t) (extra : r≤slots L)
    (hp : 0<h) (fit : c<2*u) (room : (u-1)*r+c*(t-r)<2^a)
    (lo : h≤B+1) (hi : N≤c*h+B) (cost : B*t≤2*D) :
    LaneWorks (a::L) t N D := by
  letI : Group (Fin (2^a)) := RegisterBridge.cyclicGroup (2^a)
  letI : Group (layout L).carrier := (layout L).group
  have bits : Achieves (layout L).carrier r 1 0 :=
    liftUnary (layoutCert L).2 (by omega)
  change Achieves (Fin (2^a)×(layout L).carrier) t N D
  exact flagLift (cyclicExp (2^a)) bits active hp fit room lo hi cost

theorem tenPlusOne : LaneWorks [10,1] 256 255 6528 :=
  flagLanes (h:=52) (B:=51) (u:=3) (c:=4) (r:=1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
#print axioms flagLanes
#print axioms tenPlusOne

end RegisterLimit
