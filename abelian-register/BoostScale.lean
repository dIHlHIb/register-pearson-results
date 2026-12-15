import BoostPack
namespace RegisterLimit
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero cancel)
open Slope (mul mul_add cancelR delta delta_spec delta_eq)
variable {G : Type} [Group G] {S : G → Prop} {u j k : Nat} {g x y : G}
variable {r l w : List (Nat → G)} {N E n D : Nat} {f : Nat → G}
variable {q : G → Int} {a b Z U z : Int} {t c m d L K : Nat}
variable {J P V X : Nat}
variable {B : Nat}

theorem Frame.spaceX {M : Nat} (e : Frame M E K L P J V X) : 2*X≤L := by
  have a := Nat.mul_le_mul_left (2*X) e.vp
  rw [Nat.mul_one] at a;exact Nat.le_trans a e.space

theorem Room.small {M : Nat} (h : Room M K B X) (r : Nat) (hr : r*r≤1600*M)
    (d m : Nat) (a : d≤2*X) (c : 100*K*m≤d) (endgame : X≤d ∨ r<B) :
    m+r≤X ∧ ∃ f : Nat, (f+f)*K≤d ∧ 2*(m+r)≤f+2*B := by
  have j := h.kp
  have w := h.thin r hr
  have z := Nat.mul_le_mul_right m (show 100*1≤100*K by omega)
  have u := Nat.mul_le_mul_right r (show 100*1≤100*K by omega)
  rw [Nat.mul_assoc,Nat.mul_comm K m] at c
  rw [Nat.mul_assoc,Nat.mul_comm K r] at w
  rw [Nat.mul_assoc,Nat.one_mul,Nat.mul_assoc,Nat.mul_comm K m] at z
  rw [Nat.mul_assoc,Nat.one_mul,Nat.mul_assoc,Nat.mul_comm K r] at u
  refine ⟨by omega,?_⟩
  rcases endgame with p|p
  · exact ⟨2*(m+r), by rw [Nat.add_mul,Nat.mul_assoc,Nat.add_mul];omega,by omega⟩
  exact ⟨2*m,by rw [Nat.add_mul,Nat.mul_assoc];omega,by omega⟩

theorem priceEnough (N t E D L : Nat) (a : 10*L≤E) (b : 10*L≤t)
    (big : N*t≤2*D+N*(5*L)) : frontier N t E≤((2*D:Nat):Int) := by
  have u := frontierIff.mp (binaryPlan N E t)
  have p := Int.mul_le_mul_of_nonneg_left
    (show (↑(5*L:Nat):Int)+(↑(5*L:Nat):Int)≤((min E t:Nat):Int) by omega)
    (show 0≤(N:Int) by omega)
  have m := Int.mul_le_mul_of_nonneg_right
    (show (N:Int)≤saving N+saving N by unfold saving;omega)
    (show 0≤((min E t:Nat):Int) by omega)
  rw [Int.add_mul] at m
  rw [Int.mul_add,←Int.natCast_mul] at p
  rw [binaryCost,←Int.natCast_mul] at u
  omega

theorem shortfall {p : List (Nat → G)} (perm : p.Perm (l++w++r))
    (a : 2*D+N*(5*L)<N*p.length) (b : w.length+r.length≤L)
    (q : G → Int) :
    expense N D w.length r.length < (N:Int)*(labels q l).length-(N:Int)*(3*L:Nat) := by
  have h := perm.length_eq
  rw [List.length_append,List.length_append] at h
  have u := Nat.mul_le_mul_left N
    (show 3*L+w.length+r.length+w.length+r.length≤5*L by omega)
  rw [h,Nat.mul_add,Nat.mul_add] at a
  simp only [Nat.mul_add] at u
  rw [show (labels q l).length=l.length by simp [labels],←Int.natCast_mul,←Int.natCast_mul]
  unfold expense;omega

theorem useShift (o : Safe N D (l++w++r)) (ok : BankOk N E l r q b)
    (c : Cash N w (mul g d)) (m : alphabet N l g) :
    Movable N E (labels q l) b ((↑(d*(q g).natAbs:Nat)):Int)
      (expense N D w.length r.length) := by
  have odd := ok.choose_spec.1.2.2.1
  have h := (Track.one m).times (letters _ _) odd d
  rw [shiftN] at h
  rw [Int.natCast_mul]
  by_cases p : 0≤q g
  · rw [Int.natAbs_of_nonneg p];exact shiftWindow o ok c h
  rw [show ((q g).natAbs:Int)= -q g by omega,Int.mul_neg]
  exact shiftWindow o ok c.neg (h.opp (letters _ _) odd)
#print axioms useShift
end RegisterLimit
