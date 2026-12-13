import TentPacket
import TentLoss
import OVGate

/-! Boolean coordinates as consecutive eight-sample slots. An enabled
slot contains the actual height-one signed packet of TentPacket. -/
namespace PacketOverlap
open TentLoss

def tile (b : Bool) (i : Nat) : Int := if b then TentPacket.packet 1 i else 0

def wave : List Bool → Nat → Int
  | [] => fun _ => 0
  | b::bs => TentPacket.join 8 (tile b) (wave bs)

def dot (L : Nat) (f g : Nat → Int) := total L (fun i => f i*g i)

def rightLag (L : Nat) (f g : Nat → Int) (d : Nat) :=
  dot L f (shift g d)

/-- Positive lags delay the right waveform. A negative lag delays the
left waveform after exchanging the two factors in the full-line sum. -/
def lag (z : List (Bool × Bool)) (d : Int) : Int :=
  let f := wave (z.map Prod.fst)
  let g := wave (z.map Prod.snd)
  if d<0 then rightLag (8*z.length) g f d.natAbs else rightLag (8*z.length) f g d.natAbs

theorem outside (bs : List Bool) (i : Nat) (h : 8*bs.length≤i) : wave bs i=0 := by
  induction bs generalizing i with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons,Nat.mul_succ] at h
    change TentPacket.join 8 _ _ i = 0
    simp only [TentPacket.join,if_neg (show ¬i<8 by omega)]
    exact ih _ (by omega)

private theorem splitSum (L n : Nat) (f : Nat → Int) :
    total (L+n) f = total L f + total n (fun i => f (L+i)) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    change total (L+n) f + f (L+n) = total L f + (total n _ + f (L+n))
    rw [ih]; omega

private theorem sameSum (n : Nat) (f g : Nat → Int) (h : ∀ i, i<n → f i=g i) :
    total n f=total n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total,total,ih (fun i hi => h i (by omega)),h n (by omega)]

private theorem slots (L : Nat) (a b : Bool) (x y : List Bool) :
    dot (8+L) (wave (a::x)) (wave (b::y)) =
      dot 8 (tile a) (tile b) + dot L (wave x) (wave y) := by
  unfold dot
  rw [splitSum]
  congr 1
  apply sameSum
  intro i _
  simp [wave,TentPacket.join,show ¬8+i<8 by omega,show 8+i-8=i by omega]

private theorem tile_dot : ∀ a b : Bool,
    dot 8 (tile a) (tile b) = (if a && b then 4 else 0) := by decide

theorem aligned (z : List (Bool × Bool)) :
    dot (8*z.length) (wave (z.map Prod.fst)) (wave (z.map Prod.snd)) =
      4*(OVGate.hits z:Int) := by
  induction z with
  | nil => rfl
  | cons ab z ih =>
    obtain ⟨a,b⟩ := ab
    simp only [List.length_cons,List.map_cons]
    rw [show 8*(z.length+1)=8+8*z.length by omega,slots,tile_dot,ih]
    cases a <;> cases b <;> simp [OVGate.hits,List.filter_cons] <;> omega

theorem center (z : List (Bool × Bool)) : lag z 0 = 4*(OVGate.hits z:Int) := by
  simpa [lag,rightLag,shift] using aligned z

private theorem unitTile : ∀ (a : Bool) (j : Fin 8), -1 ≤ tile a j.val ∧ tile a j.val ≤ 1 := by decide

private theorem unitWave (bs : List Bool) (i : Nat) : -1 ≤ wave bs i ∧ wave bs i ≤ 1 := by
  induction bs generalizing i with
  | nil => simp [wave]
  | cons a bs ih =>
    by_cases h : i<8
    · simpa [wave,TentPacket.join,h] using unitTile a ⟨i,h⟩
    · simpa [wave,TentPacket.join,h] using ih (i-8)

private theorem unitShift (bs : List Bool) (d i : Nat) :
    -1 ≤ shift (wave bs) d i ∧ shift (wave bs) d i ≤ 1 := by
  dsimp [shift]
  split
  · omega
  · exact unitWave _ _

private theorem energyCap (bs : List Bool) :
    dot (8*bs.length) (wave bs) (wave bs) ≤ 4*(bs.length:Int) := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    simp only [List.length_cons]
    rw [show 8*(bs.length+1)=8+8*bs.length by omega,slots,tile_dot]
    cases b <;> simp <;> omega

private theorem productBounds (a b : Int) (ha : -1≤a ∧ a≤1) (hb : -1≤b ∧ b≤1) :
    -(a*a) ≤ a*b ∧ a*b ≤ a*a := by
  have c : a = -1 ∨ a=0 ∨ a=1 := by omega
  rcases c with rfl|rfl|rfl <;> simp <;> omega

private theorem dotBounds (L : Nat) (f g : Nat → Int)
    (hf : ∀ i, -1≤f i ∧ f i≤1) (hg : ∀ i, -1≤g i ∧ g i≤1) :
    -(dot L f f) ≤ dot L f g ∧ dot L f g ≤ dot L f f := by
  induction L with
  | zero => simp [dot,total]
  | succ L ih =>
    have p := productBounds _ _ (hf L) (hg L)
    simp only [dot,total] at ih ⊢
    omega

theorem nonnegLagBounds (xs ys : List Bool) (d : Nat) :
    let v := rightLag (8*xs.length) (wave xs) (wave ys) d
    (-(4*(xs.length:Int)) ≤ v ∧ v ≤ 4*(xs.length:Int)) := by
  dsimp only [rightLag]
  have h := dotBounds (8*xs.length) _ _ (unitWave xs) (unitShift ys d)
  have e := energyCap xs
  omega

theorem signedBounds (z : List (Bool × Bool)) (d : Int) :
    -(4*(z.length:Int)) ≤ lag z d ∧ lag z d ≤ 4*(z.length:Int) := by
  unfold lag
  split
  · simpa using nonnegLagBounds (z.map Prod.snd) (z.map Prod.fst) d.natAbs
  · simpa using nonnegLagBounds (z.map Prod.fst) (z.map Prod.snd) d.natAbs

theorem bounds (z : List (Bool × Bool)) (d : Int) : (lag z d).natAbs ≤ 4*z.length := by
  have h := signedBounds z d
  omega

theorem extra (z : List (Bool × Bool)) (d : Int) :
    -lag z d ≤ 4*(z.length:Int) ∧ (d=0 → -lag z d= -4*(OVGate.hits z:Int)) := by
  constructor
  · have h := signedBounds z d; omega
  · rintro rfl; rw [center]; omega

theorem separate (f : Nat → Int) (L : Nat) (z : List (Bool × Bool)) (d : Int)
    (positive : 0<z.length) (inside : 16*z.length<L)
    (ramp : ∀ i, i≤16*z.length → f i=(i:Int)) :
    let score := TentLoss.R f L d.natAbs - lag z d
    let E := TentLoss.R f L 0
    (score≤E-4 ∨ E≤score) ∧
    (E≤score ↔ d=0 ∧ ∀ p ∈ z, ¬(p.1=true ∧ p.2=true)) := by
  have ⟨cap,on⟩ := extra z d
  have s := OVGate.separate f L z.length d.natAbs (-lag z d) z positive inside ramp cap
    (fun zero => on (by omega))
  simpa [Int.sub_eq_add_neg] using s

#print axioms center
#print axioms bounds
#print axioms extra
#print axioms separate
end PacketOverlap
