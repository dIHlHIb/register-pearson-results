import Combined
import Alignments

namespace Placed
abbrev Wave := Nat → Int
def dot (w : Nat) (f g : Wave) := TentLoss.total w (fun i => f i * g i)
def Good (w e : Nat) (f : Wave) : Prop :=
  TentLoss.total w f=0 ∧ TentPacket.moment w f=0 ∧ dot w f f=(e:Int)
def Fits (l : Nat) (f : Wave) := ∀ i, l≤i → f i=0
def put (o : Nat) (f : Wave) : Wave := TentLoss.shift f o
def plus (f g : Wave) : Wave := fun i => f i+g i
def neg (f : Wave) : Wave := fun i => -f i
def mix {α : Type} (xs : List α) (F : α → Wave) : Wave := fun i => (xs.map fun a => F a i).sum
def cnt (xs : List Bool) := (xs.filter id).length
def pad : List Nat → Wave
  | [] => fun _ => 0
  | h::hs => plus (TentPacket.packet h) (put (8*h) (pad hs))
def span (m d : Nat) := m*m*(32*(16*d))
def left (m d k i : Nat) := 2*span m d+i*m*(32*(16*d))-k
def right (m d j : Nat) := 2*span m d-j*(32*(16*d))
def row (o m d : Nat) (xs : List Bool) (sign : Bool) : Wave :=
  plus (put o (TentPacket.packet (16*d))) (put (o+4*span m d)
     (if sign then neg (PacketOverlap.wave xs) else PacketOverlap.wave xs))
end Placed
