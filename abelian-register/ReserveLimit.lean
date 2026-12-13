import ReservePhase
import AffineRectangle

namespace Slope.Reserve

/-- Dual obstruction, not a register construction. Charge assigns
    at most H*(q+1) credit at q=6, and none at q=8. -/
theorem ceiling {A C P H : Nat} {f : Nat → Nat}
    (fee : Dual.Charge 255 A C P f) (six : f 6≤7*H) (eight : f 8=0) :
    4*(256*P+C)≤4*(7934*A+1875*C)+1701*H := by
  have x := fee ⟨36,by decide⟩
  have y := fee ⟨28,by decide⟩
  change 2*P≤2*(A*36+C*6)+C ∧ (2*36+2≤255 → P≤A*36+C*6+f 6) ∧ _ at x
  change _ ∧ (2*28+2≤255 → P≤A*28+C*8+f 8) ∧ _ at y
  have good := x.2.1 (by decide)
  have pair := x.1
  have high := y.2.1 (by decide)
  have r := Nat.mul_le_mul_left 243 good
  have s := Nat.mul_le_mul_left 70 pair
  have t := Nat.mul_le_mul_left 641 high
  omega

theorem noRepricing {A C P H J : Nat} {f : Nat → Nat}
    (fee : Dual.Charge 255 A C P f) (six : f 6≤7*H) (eight : f 8=0)
    (pos : 0<H) (cap : 5*1875+7934+66<66*256+5*(J+2)) :
    256*P+C<7934*A+1875*C+H*(256+J+84) := by
  have := ceiling fee six eight
  have lo := Nat.mul_le_mul_left H (by omega : 434≤256+J+84)
  omega

theorem flexCeiling {A C P H : Nat} {f : Nat → Nat}
    (fee : Dual.Charge 255 A C P f) (six : f 6≤7*H) (eight : f 8=0) :
    4*(256*P+C)≤4*(7934*A+1881*C)+1365*H := by
  have x := fee ⟨36,by decide⟩
  have y := fee ⟨28,by decide⟩
  change 2*P≤2*(A*36+C*6)+C ∧ (2*36+2≤255 → P≤A*36+C*6+f 6) ∧ _ at x
  change _ ∧ (2*28+2≤255 → P≤A*28+C*8+f 8) ∧ _ at y
  have good := x.2.1 (by decide)
  have pair := x.1
  have high := y.2.1 (by decide)
  have r := Nat.mul_le_mul_left 195 good
  have s := Nat.mul_le_mul_left 94 pair
  have t := Nat.mul_le_mul_left 641 high
  omega

theorem noFlexRepricing {A C P H J : Nat} {f : Nat → Nat}
    (fee : Dual.Charge 255 A C P f) (six : f 6≤7*H) (eight : f 8=0)
    (pos : 0<H) (cap : 5*1881+7934+66<66*256+5*(J+2)) :
    256*P+C<7934*A+1881*C+H*(256+J) := by
  have := flexCeiling fee six eight
  have lo := Nat.mul_le_mul_left H (by omega : 356≤256+J)
  omega

#print axioms noFlexRepricing

theorem affineGap {M : Nat} (pos : 0<M) (cap : M≤2049) :
    AffineRectangle.Possible 256 255 3967 M ↔ 2018≤M := by
  by_cases lo : M<1793
  · constructor
    · rintro ⟨j,enc,b,h⟩
      have f := Register.implements (t:=256) (n:=255) (D:=3967) (M:=M)
        ⟨pos,enc,_,h⟩
      have := next f (by decide)
      omega
    · omega
  rw [AffineRectangle.byte (k:=2049-M) (by decide) (by omega) (by omega)]
  omega

theorem interval {M : Nat} (f : Register.Feasible 256 255 3967 M) : 1881≤M :=
  next f (by decide)

theorem witness : Register.Feasible 256 255 3967 2018 := by
  obtain ⟨j,enc,b,h⟩ := (affineGap (M:=2018) (by decide) (by decide)).mpr (by decide)
  exact Register.implements ⟨by decide,enc,_,h⟩

#print axioms ceiling
#print axioms noRepricing
#print axioms affineGap
#print axioms interval
#print axioms witness
end Slope.Reserve
