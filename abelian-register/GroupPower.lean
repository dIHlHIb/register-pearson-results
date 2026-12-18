import GroupPrice
namespace RegisterLimit.Weighted
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero)
open Slope (mul delta delta_eq)
open Readout
attribute [local instance] small
variable {s t : List Row} {f : Row} {i j k L d w M : Nat} {r q : Int} {J : Nat}
attribute [local instance] laneGroup dualGroup
variable {F A B : V (Dual J)}



theorem powStep (g : (Dual J)) (b : Nat) (F : V (Dual J)) :
    dr (mul g (2^b)) F=powD g (2^b) F := by
  have eq (i : Nat) : powD g i F=traceX (List.replicate i g) F := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [powD,List.replicate_succ,traceX,ih]
      funext x;unfold dr plusV tr diff;rw [add_comm x]
  rw [eq,twiceTrace]
  funext x;unfold dr plusV tr diff;rw [add_comm x]

theorem ladderStep (n : Nat) : entry J n false=mul (Weighted.main J) n := by
  induction n with
  | zero => exact entryZero J
  | succ n ih =>
    rw [Int.natCast_add,Int.natCast_one,Int.add_comm]
    have e := entryAdd J 1 n false false
    rw [Bool.false_xor,ih] at e
    rw [←Int.natCast_one,entryNat] at e
    exact e

theorem Paid.jump {u v : Int} {b : Bool}
    (p : Paid (Weighted.main J) (side J) w L d F) (k : Nat) (eq : (2:Int)^k ∣ u-v) :
    Paid (Weighted.main J) (side J) w L (d+2^k) (dr (delta (entry J u b) (entry J v b)) F) := by
  have same : delta (entry J u b) (entry J v b)=entry J (u-v) false := by
    rw [delta_eq,←entryAdd,Bool.false_xor,Int.sub_add_cancel]
  have step : Paid (Weighted.main J) (side J) w L (d+2^k) (dr (entry J ((2:Int)^k) false) F) := by
    rw [show (2:Int)^k=((2^k:Nat):Int) by clear eq; induction k with
      | zero => rfl
      | succ k ih => rw [Nat.pow_succ,Int.pow_succ,Int.natCast_mul,←ih];rfl,ladderStep,powStep]
    exact p.main _
  have pos (n : Nat) : Paid (Weighted.main J) (side J) w L (d+2^k)
      (dr (entry J (2^k*(n:Int)) false) F) := by
    induction n with
    | zero =>
      rw [Int.natCast_zero,Int.mul_zero]
      rw [entryZero]
      have a : tr (0:(Dual J)) F=F := by funext z;simp [tr,rightZero]
      rw [dr,a,cancelV];exact Paid.zero
    | succ n ih =>
      rw [Int.natCast_add,Int.natCast_one,Int.mul_add,Int.mul_one]
      exact (show Paid _ _ _ _ _ (dr (entry J (2^k*(n:Int)) false+entry J (2^k) false) F)
        from ih.sumShift step) |> fun a => by rwa [←entryAdd,Bool.false_xor] at a
  obtain ⟨l,eq⟩ := eq
  rw [same,eq]
  by_cases h : 0≤l
  · simpa [Int.toNat_of_nonneg h] using pos l.toNat
  have t : Paid (Weighted.main J) (side J) w L (d+2^k) (dr (entry J (2^k*(-l)) false) F) := by
    simpa [Int.toNat_of_nonneg (show 0≤ -l by omega)] using pos (-l).toNat
  have eq' : entry J (2^k*l) false+entry J (2^k*(-l)) false=0 := by
    rw [←entryAdd,Bool.false_xor,Int.mul_neg,Int.add_right_neg,entryZero]
  have e : dr (entry J (2^k*l) false) F =
      tr (entry J (2^k*l) false) (dr (entry J (2^k*(-l)) false) F) := by
    funext z
    simp only [tr,dr,plusV,add_assoc,eq',rightZero,Bool.xor_comm]
  rw [e];exact t.move _

#print axioms Paid.jump
end RegisterLimit.Weighted
