import WeightLane
namespace RegisterLimit.Weighted
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero cancel)
open Slope (mul mul_add delta delta_eq delta_spec)
variable {G : Type} [Group G] {g h x : G} {F Q : G → Bool} {j k m n w b r : Nat}

open RegisterLower (Code msg Fits)
open Counting (count)
variable {H : Type} [Group H] {E t N u p c v B A D : Nat}
local instance addAxes (G H : Type) [Group G] [Group H] : Group (G×H) := productGroup G H

/-- The first r long rows have auxiliary bits, the next p-r are plain
    long rows, and the rest pay the short-row error. -/
def mixed (g : G) (e : Code H) (v c u r p : Nat) : Code (G×H) :=
  fun i x => if i<p then flagCode g e v (c+1) u r i x else (mul g (min (x/v) c),0)

theorem mixedSum (g : G) (e : Code H) (active : r≤p) (le : p≤t)
    (fit : c+1<2*u) (hp : 0<v) (la : v≤A+1) (lb : N≤(c+1)*v+A)
    (sa : v≤B+1) (sb : N≤c*v+B) {x : Nat → Nat} (hx : Fits t N x) :
    ∃ z, (msg t (mixed g e v c u r p) x).1=mul g z ∧
      (msg t (mixed g e v c u r p) x).2=msg r e (fun i => selectBit v (c+1) u (x i)) ∧
      z≤(u-1)*r+(c+1)*(p-r)+c*(t-p) ∧
      (z+u*count r (fun i => selectBit v (c+1) u (x i)))*v≤count t x ∧
      count t x≤(z+u*count r (fun i => selectBit v (c+1) u (x i)))*v+A*p+B*(t-p) := by
  induction le with
  | refl =>
    have same (j) (jle : j≤p) :
        msg j (mixed g e v c u r p) x=msg j (flagCode g e v (c+1) u r) x := by
      induction j with
      | zero => rfl
      | succ j ih =>
        change mixed g e v c u r p j (x j)+msg j _ x=flagCode g e v (c+1) u r j (x j)+msg j _ x
        rw [ih (by omega),mixed,if_pos (by omega)]
    have a := digitTotal (h:=v) fit x p r
    have b := capCost hp la lb hx
    rw [Nat.min_eq_left active] at a
    rw [same p (by omega),flagRead,Nat.min_eq_left active,Nat.sub_self,Nat.mul_zero,
      Nat.mul_zero,Nat.add_zero,Nat.add_zero]
    rw [a.1] at b
    exact ⟨_,rfl,rfl,a.2,b⟩
  | @step j jle ih =>
    have chk : p≤j := jle
    obtain ⟨z,m,n,o,s,t⟩ := ih (fun i l => hx i (by omega))
    let a := min (x j/v) c
    have val : a*v≤x j ∧ x j≤a*v+B := by
      have y := capCost hp sa sb (t:=1) (x:=fun _ => x j) (fun _ _ => hx j (by omega))
      simpa [count,a] using y
    have read : msg (j+1) (mixed g e v c u r p) x =
        (mul g a,0)+msg j (mixed g e v c u r p) x := by
      change mixed g e v c u r p j (x j)+msg j _ x=_
      rw [mixed,if_neg (by omega)]
    refine ⟨a+z,?_,?_,?_,?_⟩
    · rw [read,mul_add,←m];rfl
    · rw [read,←n];exact zero_add _
    · rw [show j+1-p=j-p+1 by omega,Nat.mul_succ]
      have : a≤c := Nat.min_le_right _ _
      omega
    rw [count, Nat.add_assoc a, Nat.add_mul a,
      show j+1-p=j-p+1 by omega,Nat.mul_succ B]
    omega

theorem mixedUpper (exp : Exponent G E) (bits : Achieves H r 1 0) (active : r≤p) (le : p≤t)
    (fit : c+1<2*u) (hp : 0<v) (la : v≤A+1) (lb : N≤(c+1)*v+A)
    (sa : v≤B+1) (sb : N≤c*v+B)
    (room : (u-1)*r+(c+1)*(p-r)+c*(t-p)<E)
    (cost : A*p+B*(t-p)≤2*D) : Achieves (G×H) t N D := by
  obtain ⟨g,j⟩ := exp.element
  obtain ⟨e,d,bit⟩ := bits
  refine ⟨mixed g e v c u r p,fun z => (readout g E z.1+u*d z.2)*v+D,?_⟩
  intro x hx
  have s := bit (fun i => selectBit v (c+1) u (x i)) (by
    intro i hi;dsimp only;unfold selectBit;split <;> omega)
  have eq := Nat.le_antisymm s.2 s.1
  obtain ⟨z,m,n,o,l,h⟩ := mixedSum g e active le fit hp la lb sa sb hx
  dsimp only
  rw [m,n,readoutOk j (Nat.lt_of_le_of_lt o room),eq,Nat.add_zero]
  omega

theorem mixedLanes {L : List Nat} (extra : r≤slots L) (active : r≤p) (le : p≤t)
    (fit : c+1<2*u) (hp : 0<v) (la : v≤A+1) (lb : N≤(c+1)*v+A)
    (sa : v≤B+1) (sb : N≤c*v+B)
    (room : (u-1)*r+(c+1)*(p-r)+c*(t-p)<2^b)
    (cost : A*p+B*(t-p)≤2*D) : LaneWorks (b::L) t N D := by
  letI : Group (Fin (2^b)) := RegisterBridge.cyclicGroup (2^b)
  letI : Group (layout L).carrier := (layout L).group
  have bits : Achieves (layout L).carrier r 1 0 := liftUnary (layoutCert L).2 (by omega)
  change Achieves (Fin (2^b)×(layout L).carrier) t N D
  exact mixedUpper (cyclicExp _) bits active le fit hp la lb sa sb room cost

theorem betterTenOne : LaneWorks [10,1] 256 255 6527 :=
  mixedLanes (v:=51) (u:=3) (c:=4) (r:=1) (p:=2) (A:=50) (B:=51)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
#print axioms mixedUpper
#print axioms mixedLanes
#print axioms betterTenOne

end RegisterLimit.Weighted
