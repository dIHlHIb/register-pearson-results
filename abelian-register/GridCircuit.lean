import GridExact
/-! Four lookup tables implement a carry correction per high-capacity lane.
    Each lower-capacity lane sends only its three high bits. The compressor
    treats the high bits and the corrections as independent inputs. -/
namespace GridCircuit
open Counting

def bit (x i : Nat) := x / 2^i % 2
def lut (t a b c d : Nat) := bit t (a+2*b+4*c+8*d)

def carry (x : Nat) : Nat :=
  let b := bit x
  let p := lut 0xec3e (b 0) (b 5) (b 1) (b 6)
  let q := lut 0xce31 (b 1) (b 6) p (b 3)
  let r := lut 0xe0f8 p (b 2) (b 7) q
  lut 0xea80 r q (b 3) (b 4)

def lane (a i x : Nat) := x/32+(if i<a then carry x else 0)

set_option maxRecDepth 16384 in
theorem lanes (a i x : Nat) (hx : x≤255) :
    lane a i x=(if i<a then x/29 else x/32) ∧ lane a i x≤(if i<a then 8 else 7) ∧
    29*lane a i x≤x ∧ x≤29*lane a i x+(if i<a then 28 else 52) := by
  have tab : ∀ v : Fin 256, v.val/32+carry v.val=v.val/29 := by decide
  have eq : x/32+carry x=x/29 := tab ⟨x,by omega⟩
  unfold lane
  split <;> omega

theorem mixed {a k m : Nat} (n : a+k=256) (space : 8*a+7*k<m) :
    DetUpper.Works 256 255 (3584+12*k) m (lane a)
      (fun y => 29*y+(3584+12*k)) := by
  intro x fit
  let z := fun i => lane a i (x i)
  have bounds (i) (hi : i<256) := lanes a i (x i) (fit i hi)
  have cap := Counting.mono 256 z (fun i => if i<a then 8 else 7) (fun i hi => (bounds i hi).2.1)
  have lower := Counting.mono 256 (fun i => 29*z i) x (fun i hi => (bounds i hi).2.2.1)
  have upper := Counting.mono 256 x (fun i => 29*z i+(if i<a then 28 else 52))
    (fun i hi => (bounds i hi).2.2.2)
  rw [Counting.scale] at lower
  rw [Counting.add,Counting.scale] at upper
  have slots := Slope.blockCount a k 8 7
  have error := Slope.blockCount a k 28 52
  rw [n] at slots error
  have small : count 256 z<m := by omega
  change count 256 x≤29*(count 256 z%m)+(3584+12*k)+(3584+12*k) ∧
    29*(count 256 z%m)+(3584+12*k)≤count 256 x+(3584+12*k)
  rw [Nat.mod_eq_of_lt small]
  omega

theorem encoder :
    DetUpper.Works 256 255 3596 2048 (lane 255) (fun y => 29*y+3596) :=
  mixed (a:=255) (k:=1) (m:=2048) (by decide) (by decide)

theorem optimum (D M : Nat) (limit : M≤2048) (h : Register.Feasible 256 255 D M) :
    3596≤D := by
  have := Slope.Grid.converse h (by decide)
  omega

theorem compressor (x y z : Fin 2) :
    lut 0x96 x y z 0+2*lut 0xe8 x y z 0=x.val+y.val+z.val := by
  exact (by decide : ∀ a b c : Fin 2, lut 0x96 a b c 0+2*lut 0xe8 a b c 0=a.val+b.val+c.val) x y z

theorem decoder (x b : Nat) (hx : x<2048) (hb : b≤3968) :
    29*(x%16)+b%16+16*(29*(x/16%16)+b/16%16)+256*(29*(x/256)+b/256) = 29*x+b ∧
    29*(x%16)+b%16<512 ∧ 29*(x/16%16)+b/16%16<512 ∧ 29*(x/256)+b/256<256 ∧
    29*x+b<65536 := by omega

#print axioms lanes
#print axioms mixed
#print axioms encoder
#print axioms optimum
#print axioms compressor
#print axioms decoder
end GridCircuit
