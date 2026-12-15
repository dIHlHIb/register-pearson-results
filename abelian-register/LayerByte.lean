import LayerSplit
namespace RegisterLimit.Weighted
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero cancel)
open Slope (mul mul_add delta delta_eq delta_spec)
variable {G : Type} [Group G] {g h x : G} {F Q : G → Bool} {j k m n w b r : Nat}

variable {D : Nat}

theorem eightThree : LaneWorks [8,3] 256 255 16096 := by
  have p := (((start 255 128 64).more (a:=0) (c:=2) (L:=127) (by unfold FitsRow;decide) 1).more
    (a:=1) (c:=1) (L:=63) (by unfold FitsRow;decide) 5).more
    (a:=1) (c:=0) (L:=127) (by unfold FitsRow;decide) 250
  exact layeredLanes (L:=[8]) (M:=[3]) (D:=16096) (by decide) (by decide) p
    (by decide) (by decide) (by decide)

theorem eightOneTwo : LaneWorks [8,1,2] 256 255 16160 := by
  have p := ((start 255 128 64).more (a:=1) (c:=1) (L:=63) (by unfold FitsRow;decide) 3).more
    (a:=1) (c:=0) (L:=127) (by unfold FitsRow;decide) 253
  exact layeredLanes (L:=[8,1]) (M:=[2]) (D:=16160) (by decide) (by decide) p
    (by decide) (by decide) (by decide)

theorem eightBits : LaneWorks [8,1,1,1] 256 255 16192 := by
  have p := ((start 255 128 64).more (a:=1) (c:=1) (L:=63) (by unfold FitsRow;decide) 2).more
    (a:=1) (c:=0) (L:=127) (by unfold FitsRow;decide) 254
  exact layeredLanes (L:=[8,1]) (M:=[1,1]) (D:=16192) (by decide) (by decide) p
    (by decide) (by decide) (by decide)

theorem nineTwo : LaneWorks [9,2] 256 255 10858 := by
  have p := (((start 255 85 43).more (a:=1) (c:=2) (L:=84) (by unfold FitsRow;decide) 1).more
    (a:=2) (c:=1) (L:=42) (by unfold FitsRow;decide) 1).more
    (a:=2) (c:=0) (L:=85) (by unfold FitsRow;decide) 254
  exact layeredLanes (L:=[9]) (M:=[2]) (D:=10858) (by decide) (by decide) p
    (by decide) (by decide) (by decide)

theorem nineBits : LaneWorks [9,1,1] 256 255 10859 := by
  have p := ((start 255 85 43).more (a:=2) (c:=1) (L:=42) (by unfold FitsRow;decide) 1).more
    (a:=2) (c:=0) (L:=85) (by unfold FitsRow;decide) 255
  exact layeredLanes (L:=[9,1]) (M:=[1]) (D:=10859) (by decide) (by decide) p
    (by decide) (by decide) (by decide)

theorem splitLoss {L : List Nat} (low : slots L≤4)
    (ok : LaneWorks (8::L) 256 255 D) : 16106≤D := by
  have s := laneLower priceEight ok;omega
#print axioms eightThree
#print axioms eightOneTwo
#print axioms eightBits
#print axioms nineTwo
#print axioms nineBits
#print axioms splitLoss

end RegisterLimit.Weighted
