import Placed

namespace Placed

def Gentle (f : Wave) :=
  f 0=0 ∧ ∀ i, -1≤f (i+1)-f i ∧ f (i+1)-f i≤1

private theorem zeroGentle : Gentle (fun _ => 0) := by simp [Gentle]

theorem negGentle {f : Wave} (h : Gentle f) : Gentle (neg f) := by
  obtain ⟨first,steps⟩ := h
  refine ⟨by simp [neg,first],?_⟩
  intro i
  have := steps i
  unfold neg
  omega

theorem plusGentle {f g : Wave} (a : Gentle f) (b : Gentle g)
    (sep : ∀ i, (f i=0 ∧ f (i+1)=0) ∨ (g i=0 ∧ g (i+1)=0)) :
    Gentle (plus f g) := by
  refine ⟨by simp [plus,a.1,b.1],?_⟩
  intro i
  rcases sep i with ⟨fi,fn⟩|⟨gi,gn⟩
  · simpa [plus,fi,fn] using b.2 i
  · simpa [plus,gi,gn] using a.2 i

private theorem joinGentle {f g : Wave} (n : Nat) (a : Gentle f) (b : Gentle g)
    (last : f n=0) : Gentle (TentPacket.join n f g) := by
  constructor
  · unfold TentPacket.join
    split <;> simp [a.1,b.1]
  · intro i
    by_cases before : i+1<n
    · simpa [TentPacket.join,before,show i<n by omega] using a.2 i
    · by_cases atEnd : i<n
      · have edge : i+1=n := by omega
        have h := a.2 i
        rw [edge,last] at h
        simpa [TentPacket.join,before,atEnd,edge,b.1] using h
      · simpa [TentPacket.join,before,atEnd,show i+1-n=i-n+1 by omega] using b.2 (i-n)

theorem putGentle (o : Nat) {f : Wave} (a : Gentle f) : Gentle (put o f) :=
  joinGentle o zeroGentle a rfl

private theorem tentFits (h : Nat) : Fits (2*h) (TentPacket.tent h) := by
  intro i hi
  simp [TentPacket.tent,TentPacket.join,show ¬i<h by omega,show ¬i-h<h by omega]

private theorem tentGentle (h : Nat) : Gentle (TentPacket.tent h) := by
  constructor
  · cases h <;> simp [TentPacket.tent,TentPacket.join]
  · intro i
    simp only [TentPacket.tent,TentPacket.join]
    split <;> repeat' split
    all_goals omega

theorem packetGentle (h : Nat) : Gentle (TentPacket.packet h) := by
  have tent := tentGentle h
  have last := tentFits h (2*h) (Nat.le_refl _)
  have lastNeg : neg (TentPacket.tent h) (2*h)=0 := by simp [neg,last]
  exact joinGentle (2*h) tent
    (joinGentle (2*h) (negGentle tent)
      (joinGentle (2*h) (negGentle tent) tent lastNeg) lastNeg) last

private theorem packetFits (h : Nat) : Fits (8*h) (TentPacket.packet h) := by
  intro i hi
  simp only [TentPacket.packet,TentPacket.join,if_neg (show ¬i<2*h by omega),
    if_neg (show ¬i-2*h<2*h by omega),if_neg (show ¬i-2*h-2*h<2*h by omega)]
  exact tentFits h _ (by omega)

theorem waveGentle (xs : List Bool) : Gentle (PacketOverlap.wave xs) := by
  induction xs with
  | nil => exact zeroGentle
  | cons x xs ih =>
    cases x with
    | false => exact joinGentle 8 zeroGentle ih rfl
    | true => exact joinGentle 8 (packetGentle 1) ih (packetFits 1 8 (by decide))

theorem padGentle (hs : List Nat) : Gentle (pad hs) := by
  induction hs with
  | nil => exact zeroGentle
  | cons h hs ih =>
    have join : pad (h::hs)=TentPacket.join (8*h) (TentPacket.packet h) (pad hs) := by
      funext i
      by_cases active : i<8*h
      · simp [pad,plus,put,TentLoss.shift,TentPacket.join,active]
      · simp [pad,plus,put,TentLoss.shift,TentPacket.join,active,packetFits h i (by omega)]
    rw [join]
    exact joinGentle _ (packetGentle _) ih (packetFits _ _ (Nat.le_refl _))

#print axioms packetGentle
#print axioms waveGentle
#print axioms padGentle
#print axioms plusGentle
#print axioms putGentle
#print axioms negGentle
end Placed
