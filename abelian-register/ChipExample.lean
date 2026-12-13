import TwoBit
/-! Exact width for a nontrivial, nonbinary and lossy instance.
256 senders with eight-bit values, allowed absolute error 4096. -/
namespace ChipExample

theorem necessary (M : Nat) (h : Register.Feasible 256 255 4096 M) :
    1237 ≤ M := by
  have := RegisterSharp.smooth 256 255 4096 M (by decide) h
  omega

theorem sufficient :
    DetUpper.Works 256 255 4096 2048
      (fun i v => if i < 255 then v / 32 else 0)
      (fun y => 32*y+4080) := by
  exact DetUpper.padded_protocol 256 255 4096 255 32 (by decide) (by decide)
    (by decide) 2048 (by decide)

theorem eleven :
    Register.Feasible 256 255 4096 (2^11) ∧
    ∀ M, Register.Feasible 256 255 4096 M → 2^10 < M := by
  exact ⟨Register.implements ⟨by decide,_,_,sufficient⟩,
    fun M h => Nat.lt_of_lt_of_le (by decide) (necessary M h)⟩
#print axioms sufficient
#print axioms eleven
end ChipExample
