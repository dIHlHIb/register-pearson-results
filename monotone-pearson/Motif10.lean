import MotifData
namespace TripleSearch.Frame
open BlockError Coherent CorrelationKernel
open Ledger MarginRaw PatternBound Trace
open Universal

def code10 : List Motif := [
  ⟨26881124742639,[1, 1, 1, -1, -1, -1],[[2, 1, 0, -1, -2]]⟩,
  ⟨30536957137128,[1, 1, 1, 1, 1],[[1, 1, 1, 1, 1, 1]]⟩,
  ⟨46165633239224,[1, -1, 1, -1, 1, -1],[[1, -1], [1, -1]]⟩,
  ⟨240956351178019,[1, -1, -1, 1, 1, -1],[[1, 0, -1]]⟩,
  ⟨311853908167360,[1, -1, 1, 1, -1, 1],[[1, -1]]⟩,
  ⟨2090916412600,[1, 1, 1],[[7, 5, 3, 1, -1, -3, -5, -7]]⟩,
  ⟨7936230078528,[1, -1, 1, -1, -1, 1, -1, 1, -1],[[1, -1]]⟩,
  ⟨9453690901746,[1, 1, -1, -1, -1, 1, 1],[[3, 1, -1, -3]]⟩,
  ⟨41540436146902,[1, 1, -1, -1, 1, 1, -1, -1],[[1, 0, -1]]⟩,
  ⟨35939628279608,[1, -1, -1, 1, -1, -1, 1, -1],[[1, -1]]⟩
]

def mass10 : Int := 27483261423415200
def leading10 : Int := 29169067755722592
def constant10 : Int := 1207745013848823488

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem certificate10 : valid code10 mass10 leading10 constant10 := by
  decide +kernel

#print axioms certificate10
end TripleSearch.Frame
