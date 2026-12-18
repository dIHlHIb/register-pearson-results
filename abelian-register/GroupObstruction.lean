import GroupPower
namespace RegisterLimit.Weighted
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero)
open Slope (mul delta delta_eq)
open Readout
attribute [local instance] small
variable {s t : List Row} {f : Row} {i j k L d w M : Nat} {r q : Int} {J : Nat}
attribute [local instance] laneGroup dualGroup
variable {F A B : V (Dual J)}


variable {x y u v : Int} {b : Bool} {D : Nat} {dec : Decoder}

/-- A widely separated pair that agrees on the flag and on k low bits.
    For indices below 2^k, that pair approximates the identity by itself.
    For the remaining indices switch to a shallower supporting line. -/
theorem blockGain (X : Run s x u b) (Y : Run s y v b)
    (low : (2:Int)^k ∣ u-v) {P C Q : Nat}
    (small : Q≤P) (price : ∀ i, C≤gapAt 255 w i+Q*i)
    (sep : r≤x-y) (cost : r≤(C:Int)*s.length+(P-Q:Nat)*((2^k:Nat):Int)) :
    Ticket J w P s r := by
  apply Ticket.ofApprox
  intro L d F p i
  by_cases h : i<2^k
  · refine ⟨tr (delta (entry J u b) (entry J v b)) F,?_,(p.jump (b:=b) k low).weaken (by omega)⟩
    intro z e
    refine ⟨x,y,u,v,b,b,X,Y,?_,e⟩
    rw [←Int.natCast_mul];omega
  obtain ⟨A,l,q⟩ := blockApprox price p s i
  refine ⟨A,l.down ?_,q⟩
  have a : ((P-Q:Nat):Int)*((2^k:Nat):Int) ≤ ((P-Q:Nat):Int)*(i:Int) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have z := Int.sub_mul (P:Int) Q (i:Int)
  rw [show ((P-Q:Nat):Int)=(P:Int)-Q by omega] at a cost
  omega

theorem fourPrices (i : Nat) :
    99≤gapAt 255 4 i+12*i ∧ 87≤gapAt 255 4 i+9*i ∧ 72≤gapAt 255 4 i+6*i := by
  by_cases h : i<12
  · exact (show ∀ j : Fin 12, 99≤gapAt 255 4 j.val+12*j.val ∧
      87≤gapAt 255 4 j.val+9*j.val ∧ 72≤gapAt 255 4 j.val+6*j.val by decide) ⟨i,h⟩
  omega

theorem bonus (X : Run s x u b) (Y : Run s y v b)
    (low : (2:Int)^k ∣ u-v) (sep : 99*(s.length:Int)+r≤x-y)
    (cost : 12*(s.length:Int)+r≤3*((2^k:Nat):Int) ∨
            27*(s.length:Int)+r≤6*((2^k:Nat):Int)) :
    Ticket J 4 12 s (99*(s.length:Int)+r) := by
  rcases cost with a | a
  · exact blockGain X Y low (by decide) (fun i => (fourPrices i).2.1) sep (by
      change _≤87*(s.length:Int)+3*((2^k:Nat):Int);omega)
  · exact blockGain X Y low (by decide) (fun i => (fourPrices i).2.2) sep (by
      change _≤72*(s.length:Int)+6*((2^k:Nat):Int);omega)

/-- Block certificate for any number of byte rows, no conditions on the decoder. -/
theorem groupBound (ok : Window ((2^J:Nat):Int) (s++t) dec D)
    (a : Ticket J 4 12 s (99*(s.length:Int)+r)) :
    99*((s++t).length:Int)+r≤(D:Int)+12*(((2^J:Nat):Int)+3) := by
  have h := Ticket.bound (Ticket.add a (baseTicket t (fun i => (fourPrices i).1))) ok
  rw [List.length_append];omega

theorem blockLimit (n : 2^J=4*(s++t).length) (ok : Window ((2^J:Nat):Int) (s++t) dec D) (win : D≤51*(s++t).length+5)
    (X : Run s x u b) (Y : Run s y v b) (low : (2:Int)^k ∣ u-v)
    (large : 4*s.length+14≤2^k ∨ (2≤s.length ∧ 8*s.length≤2^k)) :
    x-y≤99*(s.length:Int)+41 := by
  apply Classical.byContradiction
  intro h
  have div : 4∣(2:Nat)^k := Nat.pow_dvd_pow 2 (by
    by_cases z : k≤1
    · have := Nat.pow_le_pow_right (show 0<2 by decide) z;omega
    omega : 2≤k)
  have a := bonus (J:=J) (r:=42) X Y low (by omega) (by omega)
  have g := groupBound ok a
  omega

theorem groupExclusionWide (n : 2^J=4*(s++t).length) (ok : Window ((2^J:Nat):Int) (s++t) dec D) (win : D+3≤51*(s++t).length)
    (X : Run s x u b) (Y : Run s y v b) (low : (2:Int)^k ∣ u-v)
    (large : 4*s.length+11≤2^k ∨ (2≤s.length ∧ 8*s.length≤2^k)) :
    x-y≤99*(s.length:Int)+33 := by
  apply Classical.byContradiction
  intro h
  have div : 4∣(2:Nat)^k := Nat.pow_dvd_pow 2 (by
    by_cases z : k≤1
    · have := Nat.pow_le_pow_right (show 0<2 by decide) z;omega
    omega : 2≤k)
  have a := bonus (J:=J) (r:=34) X Y low (by omega) (by omega)
  have g := groupBound ok a
  omega

theorem groupExclusion (n : (s++t).length=256) (ok : Band (s++t) dec D) (win : D≤13053)
    (X : Run s x u b) (Y : Run s y v b) (low : (2:Int)^k ∣ u-v)
    (large : 4*s.length+11≤2^k ∨ (2≤s.length ∧ 8*s.length≤2^k)) :
    x-y≤99*(s.length:Int)+33 := by
  exact groupExclusionWide (J:=10) (by omega) ok (by omega) X Y low large

#print axioms blockGain
#print axioms groupBound
#print axioms groupExclusion
end RegisterLimit.Weighted
