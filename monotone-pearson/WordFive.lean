import WordRolling
namespace TripleSearch

namespace FiveWindow
open SwitchPoly

def parameter : List Int :=
  [46794110608074808276865998031,
   -25316261124183530568287515312,
   -76725293052295625352424232592,
   69647923165600537948991840192,
   -18871393301889885841071487904,
   1320706109848350915559655680,
   69323332021004769967117568,
   -3369498259200943970092032,
   16188647852615690802944]

def E : Poly := [6, 17, 18, 4, 2, 6, 3, 4, 1]
def J : Poly := [1, 12, 1]
def K : Poly := [7, 4, 20, 1]
def L : Poly := [35, 9, 19, 1]
def R : Poly := [56, 7, 63, 61, 9, 14, 47, 1]

def reduced (p : Nat) := parameter.map (fun a => (a % (p:Int)).toNat)
theorem inert : reduced 19 = times 19 12 E := by decide
theorem threeFactors : reduced 47 = times 47 45 (product 47 J (product 47 K L)) := by decide
theorem fixedPoint : reduced 67 = times 67 27 (product 67 [60,1] R) := by decide

set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

theorem unitE3 : unitGap 19 E 3 [17, 17, 13, 11, 5, 12, 5, 9] [5, 15, 10, 2, 6, 15, 9] = true := by decide +kernel
theorem unitE4 : unitGap 19 E 4 [8, 15, 10, 7, 14, 4, 12, 9] [17, 4, 16, 16, 3, 11, 1] = true := by decide +kernel
theorem unitJ1 : unitGap 47 J 1 [12, 2] [4] = true := by decide +kernel
theorem unitK1 : unitGap 47 K 1 [12, 35] [25] = true := by decide +kernel
theorem unitL1 : unitGap 47 L 1 [9, 40, 40] [41, 36] = true := by decide +kernel
theorem unitR2 : unitGap 67 R 2 [18, 62, 42, 52, 4, 45, 55] [49, 1, 46, 46, 6, 13] = true := by decide +kernel
theorem unitR3 : unitGap 67 R 3 [47, 18, 6, 0, 55, 55, 5] [49, 47, 66, 38, 13, 19] = true := by decide +kernel

#print axioms inert
#print axioms threeFactors
#print axioms fixedPoint
#print axioms unitE3
#print axioms unitE4
#print axioms unitJ1
#print axioms unitK1
#print axioms unitL1
#print axioms unitR2
#print axioms unitR3

end FiveWindow
end TripleSearch
