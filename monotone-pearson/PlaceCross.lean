import Placed

/-! Cross inner product of two full placed rows on the actual finite window. -/
namespace Placed
open TentLoss

private theorem tentFits (h : Nat) : Fits (2*h) (TentPacket.tent h) := by
  intro i hi
  simp [TentPacket.tent,TentPacket.join,show ¬i<h by omega,show ¬i-h<h by omega]

private theorem joinFits (a b : Nat) (f g : Wave) (hg : Fits b g) :
    Fits (a+b) (TentPacket.join a f g) := by
  intro i hi
  simp [TentPacket.join,show ¬i<a by omega,hg _ (by omega : b≤i-a)]

private theorem gateFits (h : Nat) : Fits (8*h) (TentPacket.packet h) := by
  rw [show 8*h=2*h+(2*h+(2*h+2*h)) by omega]
  exact joinFits _ _ _ _ (joinFits _ _ _ _ (joinFits _ _ _ _ (tentFits h)))

private theorem totSame (w : Nat) (f g : Wave) (he : ∀ i, f i=g i) : total w f=total w g :=
  congrArg (total w) (funext he)

private theorem shifted (w o : Nat) (f : Wave) :
    total w (put o f)=total (w-o) f := by
  induction w with
  | zero => simp [total]
  | succ w ih =>
    change total w (put o f)+put o f w=_
    rw [ih]
    by_cases h : w<o
    · have l : w-o=0 := by omega
      have r : w+1-o=0 := by omega
      simp [put,shift,h,l,r]
    · rw [show w+1-o=(w-o)+1 by omega,total]
      simp [put,shift,h]

private theorem cut (w L : Nat) (f : Wave) (hf : Fits L f) (hw : L≤w) :
    total w f=total L f := by
  induction w with
  | zero => rw [show L=0 by omega]
  | succ w ih =>
    by_cases eq : L=w+1
    · rw [eq]
    · have h : L≤w := by omega
      rw [total,hf w h,Int.add_zero,ih h]

private theorem slice (w o L : Nat) (f g : Wave) (hf : Fits L f) (h : o+L≤w) :
    dot w (put o f) g=total L (fun i => f i*g (o+i)) := by
  unfold dot
  have e : (fun i => put o f i*g i)=put o (fun j => f j*g (o+j)) := by
    funext i
    by_cases hi : i<o
    · simp [put,shift,hi]
    · simp [put,shift,hi,show o+(i-o)=i by omega]
  rw [e,shifted]
  exact cut _ _ _ (fun i hi => by simp [hf i hi]) (by omega)

private theorem atLag (w o p L : Nat) (f g : Wave) (hf : Fits L f)
    (op : o≤p) (hw : o+L≤w) :
    dot w (put o f) (put p g)=PacketOverlap.rightLag L f g (p-o) := by
  rw [slice w o L f _ hf hw]
  apply totSame
  intro i
  by_cases b : i<p-o
  · simp [put,shift,b,show o+i<p by omega]
  · simp [put,shift,b,show ¬o+i<p by omega,show o+i-p=i-(p-o) by omega]

private theorem commute (w : Nat) (f g : Wave) : dot w f g=dot w g f :=
  totSame _ _ _ (fun _ => Int.mul_comm _ _)

private theorem separated (w o p L : Nat) (f g : Wave) (hf : Fits L f) (h : o+L≤p) :
    dot w (put o f) (put p g)=0 := by
  have e (i : Nat) : put o f i*put p g i=0 := by
    by_cases hi : i<p
    · simp [put,shift,hi]
    · have bound : L≤i-o := by omega
      simp [put,shift,hi,show ¬i<o by omega,hf _ bound]
  unfold dot
  rw [totSame w _ (fun _ => 0) e]
  induction w with
  | zero => rfl
  | succ w ih => rw [total,ih,Int.add_zero]

private theorem negativePut (o : Nat) (f : Wave) : put o (neg f)=neg (put o f) := by
  funext i
  by_cases h : i<o <;> simp [neg,put,shift,h]

private theorem expandDot (w : Nat) (a b c d : Wave) :
    dot w (plus a b) (plus c (neg d))=
    dot w a c-dot w a d+dot w b c-dot w b d := by
  induction w with
  | zero => rfl
  | succ w ih =>
    simp only [dot,total,plus,neg,Int.add_mul,Int.mul_add,Int.mul_neg] at ih ⊢
    omega

theorem crossRow (w o p m d : Nat) (z : List (Bool × Bool)) (len : z.length=d)
    (mp : 0<m) (lo : span m d≤o) (lp : span m d≤p) (ho : o≤3*span m d)
    (hp : p≤3*span m d) (room : 8*span m d≤w) :
    dot w (row o m d (z.map Prod.fst) false) (row p m d (z.map Prod.snd) true)=
      Combined.score z ((p:Int)-(o:Int)) := by
  let s := span m d
  let G := TentPacket.packet (16*d)
  let X := PacketOverlap.wave (z.map Prod.fst)
  let Y := PacketOverlap.wave (z.map Prod.snd)
  let dist := (p:Int)-(o:Int)
  change s≤o at lo
  change s≤p at lp
  change o≤3*s at ho
  change p≤3*s at hp
  change 8*s≤w at room
  have width : 32*(16*d)≤s := Nat.le_mul_of_pos_left _ (Nat.mul_pos mp mp)
  have fg : Fits (8*(16*d)) G := gateFits _
  have fx : Fits (8*d) X := by
    intro i hi
    apply PacketOverlap.outside
    simpa [len] using hi
  have fy : Fits (8*d) Y := by
    intro i hi
    apply PacketOverlap.outside
    simpa [len] using hi
  have gate : dot w (put o G) (put p G)=TentLoss.R G (8*(16*d)) dist.natAbs := by
    by_cases order : o≤p
    · have e : dist.natAbs=p-o := by unfold dist; omega
      rw [e]; exact atLag _ _ _ _ G G fg order (by omega)
    · have e : dist.natAbs=o-p := by unfold dist; omega
      rw [commute,e]; exact atLag _ _ _ _ G G fg (by omega) (by omega)
  have data : dot w (put (o+4*s) X) (put (p+4*s) Y)=PacketOverlap.lag z dist := by
    by_cases order : o≤p
    · have e : dist.natAbs=(p+4*s)-(o+4*s) := by unfold dist; omega
      simp only [PacketOverlap.lag,if_neg (show ¬dist<0 by unfold dist; omega),len,e]
      exact atLag _ _ _ _ X Y fx (by omega) (by omega)
    · have e : dist.natAbs=(o+4*s)-(p+4*s) := by unfold dist; omega
      simp only [PacketOverlap.lag,if_pos (show dist<0 by unfold dist; omega),len,e]
      rw [commute]; exact atLag _ _ _ _ Y X fy (by omega) (by omega)
  have first := separated w o (p+4*s) _ G Y fg (by omega)
  have second : dot w (put (o+4*s) X) (put p G)=0 := by
    rw [commute]; exact separated _ _ _ _ _ _ fg (by omega)
  change dot w (plus (put o G) (put (o+4*s) X)) (plus (put p G) (put (p+4*s) (neg Y)))=_
  rw [negativePut,expandDot,first,second,gate,data,Int.sub_zero,Int.add_zero]
  simp only [Combined.score,len]
  rfl

#print axioms crossRow
end Placed
