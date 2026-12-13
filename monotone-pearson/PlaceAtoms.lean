import Placed

/-! Translation, padding, and concatenation of the actual finite packets. -/
namespace Placed
open TentLoss

private theorem zeroTotal (n : Nat) : total n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ _ ih => simp [total,ih]

private theorem pointTotal (n : Nat) (f g : Wave) (eq : ∀ i, i<n → f i = g i) :
    total n f = total n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total,total,ih (fun i hi => eq i (by omega)),eq n (by omega)]

private theorem splitTotal (n m : Nat) (f : Wave) :
    total (n+m) f = total n f + total m (fun j => f (n+j)) := by
  induction m with
  | zero => simp [total]
  | succ m ih =>
    change total (n+m) f + f (n+m) = total n f + (total m _ + f (n+m))
    rw [ih,Int.add_assoc]

private theorem parts (n m : Nat) (f g : Wave) (k : Nat → Int → Int) :
    total (n+m) (fun i => k i (TentPacket.join n f g i)) =
      total n (fun i => k i (f i)) + total m (fun i => k (n+i) (g i)) := by
  rw [splitTotal]
  congr 1
  · apply pointTotal
    intro i hi
    simp [TentPacket.join,hi]
  · apply pointTotal
    intro i _
    simp [TentPacket.join, show ¬n+i<n by omega, show n+i-n=i by omega]

private theorem movedMoment (n m : Nat) (g : Wave) :
    total m (fun i => ((n+i : Nat):Int)*g i) =
      (n:Int)*total m g + TentPacket.moment m g := by
  induction m with
  | zero => simp [total,TentPacket.moment]
  | succ m ih =>
    simp only [total, TentPacket.moment, Int.natCast_add, Int.add_mul, Int.mul_add] at ih ⊢
    omega

private theorem goodJoin {n m a b : Nat} {f g : Wave} (hf : Good n a f) (hg : Good m b g) :
    Good (n+m) (a+b) (TentPacket.join n f g) := by
  obtain ⟨fm,ff,fe⟩ := hf
  obtain ⟨gm,gf,ge⟩ := hg
  have mass := parts n m f g (fun _ v => v)
  have first := parts n m f g (fun i v => (i:Int)*v)
  have energy := parts n m f g (fun _ v => v*v)
  simp only [] at mass first energy
  rw [movedMoment,gm,gf,Int.mul_zero,Int.zero_add] at first
  unfold TentPacket.moment at ff
  unfold dot at fe ge
  exact ⟨by rw [mass,fm,gm,Int.zero_add],
    by change total _ _ = 0; rw [first,ff,Int.zero_add],
    by change total _ _ = _; rw [energy,fe,ge,Int.natCast_add]⟩

private theorem goodZero (n : Nat) : Good n 0 (fun _ => 0) := by
  simp [Good, TentPacket.moment, dot, zeroTotal]

private theorem fitJoin {n m : Nat} (f : Wave) {g : Wave} (fg : Fits m g) :
    Fits (n+m) (TentPacket.join n f g) := by
  intro i hi
  simp only [TentPacket.join, if_neg (show ¬i<n by omega)]
  exact fg _ (by omega)

private theorem extendTotal {n w : Nat} {f : Wave} (fit : Fits n f) (room : n≤w) :
    total w f = total n f := by
  rw [show w = n+(w-n) by omega,splitTotal]
  have tail := pointTotal (w-n) (fun i => f (n+i)) (fun _ => 0)
    (fun i _ => fit _ (by omega))
  rw [tail,zeroTotal,Int.add_zero]

private theorem goodExtend {n w e : Nat} {f : Wave} (fit : Fits n f) (room : n≤w)
    (hg : Good n e f) : Good w e f := by
  obtain ⟨mass,first,en⟩ := hg
  refine ⟨(extendTotal fit room).trans mass, ?_, ?_⟩
  · unfold TentPacket.moment at first ⊢
    exact (extendTotal (fun i hi => by simp [fit i hi]) room).trans first
  · unfold dot at en ⊢
    exact (extendTotal (fun i hi => by simp [fit i hi]) room).trans en

theorem putGood {w o l e : Nat} {f : Wave} (fit : Fits l f)
    (good : Good l e f) (room : o+l≤w) : Good w e (put o f) := by
  change Good w e (TentPacket.join o (fun _ => 0) f)
  apply goodExtend (fitJoin _ fit) room
  simpa only [Nat.zero_add] using goodJoin (goodZero o) good

theorem packetGood (h : Nat) : Fits (8*h) (TentPacket.packet h) ∧
    Good (8*h) (Combined.E h) (TentPacket.packet h) := by
  have tentFit : Fits (2*h) (TentPacket.tent h) := by
    intro i hi
    simp [TentPacket.tent,TentPacket.join,show ¬i<h by omega,show ¬i-h<h by omega]
  constructor
  · rw [show 8*h=2*h+(2*h+(2*h+2*h)) by omega]
    exact fitJoin _ (fitJoin _ (fitJoin _ tentFit))
  · refine ⟨TentPacket.packet_zero_sum h,TentPacket.packet_zero_moment h,?_⟩
    simpa [dot,TentLoss.R,TentLoss.shift] using Combined.packet_center h

private theorem goodTile (b : Bool) : Good 8 (if b then 4 else 0) (PacketOverlap.tile b) := by
  cases b with
  | false => exact goodZero 8
  | true => exact (packetGood 1).2

theorem waveGood (xs : List Bool) : Fits (8*xs.length) (PacketOverlap.wave xs) ∧
    Good (8*xs.length) (4*cnt xs) (PacketOverlap.wave xs) := by
  refine ⟨PacketOverlap.outside xs, ?_⟩
  induction xs with
  | nil => exact goodZero 0
  | cons b xs ih =>
    change Good (8*(xs.length+1)) (4*cnt (b::xs)) (TentPacket.join 8 _ _)
    rw [show 8*(xs.length+1) = 8+8*xs.length by omega]
    have hj := goodJoin (goodTile b) ih
    have amount : 4*cnt (b::xs) = (if b then 4 else 0)+4*cnt xs := by
      cases b <;> simp [cnt,List.filter_cons] <;> omega
    rw [amount]
    exact hj

private theorem addPutJoin {n : Nat} {f : Wave} (fit : Fits n f) (g : Wave) :
    plus f (put n g) = TentPacket.join n f g := by
  funext i
  by_cases hi : i<n
  · simp [plus,put,shift,TentPacket.join,hi]
  · simp [plus,put,shift,TentPacket.join,hi,fit i (by omega)]

theorem padGood (hs : List Nat) : Fits (8*hs.sum) (pad hs) ∧
    Good (8*hs.sum) (4*Packing.budget hs) (pad hs) := by
  induction hs with
  | nil => exact ⟨fun _ _ => rfl, goodZero 0⟩
  | cons h hs ih =>
    have atH := packetGood h
    rw [pad,addPutJoin atH.1,List.sum_cons,Nat.mul_add]
    refine ⟨fitJoin _ ih.1,?_⟩
    have amount : 4*Packing.budget (h::hs) = Combined.E h + 4*Packing.budget hs := by
      simp [Packing.budget,Combined.E,Nat.mul_add]
    rw [amount]
    exact goodJoin atH.2 ih.2

#print axioms putGood
#print axioms packetGood
#print axioms waveGood
#print axioms padGood
end Placed
