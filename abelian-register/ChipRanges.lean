import BytePrices
import PlateauExact
namespace Slope.Bytes

theorem lowerBand {M D : Nat} (lo : 1782≤M) (hi : M≤1824) :
    Register.Feasible 256 255 D M ↔ 3968+16*(1793-M)≤D := by
  by_cases top : 1793≤M
  · simpa only [Nat.sub_eq_zero_of_le top,Nat.mul_zero,Nat.add_zero] using
      chipPlateau D M top hi
  have test : row7.Eligible 256 (1793-M) := by
    simp only [Entry.Eligible,Entry.limit,row7]
    omega
  have ans := Entry.exact (D:=D) ok7 test
  change Register.Feasible 256 255 D (1793-(1793-M)) ↔
    31*256+32*(1793-M)≤2*D at ans
  rw [show 1793-(1793-M)=M by omega] at ans
  rw [ans]
  omega

theorem upperBand {M D : Nat} (lo : 2044≤M) (hi : M≤2049) :
    Register.Feasible 256 255 D M ↔ 3584+12*(2049-M)≤D := by
  have test : row8.Eligible 256 (2049-M) := by
    simp only [Entry.Eligible,Entry.limit,row8]
    omega
  have ans := Entry.exact (D:=D) ok8 test
  change Register.Feasible 256 255 D (2049-(2049-M)) ↔
    28*256+24*(2049-M)≤2*D at ans
  rw [show 2049-(2049-M)=M by omega] at ans
  rw [ans]
  omega

#print axioms lowerBand
#print axioms upperBand
end Slope.Bytes
