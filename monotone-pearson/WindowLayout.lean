import WindowBasis
import PlaceAtoms
import PlaceMix
import PlaceCross

namespace Placed
open Combined
variable {m d : Nat}

private theorem flipTotal (w : Nat) (f : Wave) :
    TentLoss.total w (neg f) = -TentLoss.total w f := by
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [TentLoss.total,TentLoss.total,ih]
    unfold neg; omega

private theorem flipGood {w e : Nat} {f : Wave} (h : Good w e f) :
    Good w e (neg f) := by
  refine ⟨by rw [flipTotal,h.1]; rfl,?_,?_⟩
  · have eq : (fun i : Nat => (i:Int)*neg f i)=neg (fun i : Nat => (i:Int)*f i) := by
      funext i; simp [neg,Int.mul_neg]
    unfold TentPacket.moment
    rw [eq,flipTotal]
    have z := h.2.1
    unfold TentPacket.moment at z
    rw [z]; rfl
  · simpa only [dot,neg,Int.neg_mul_neg] using h.2.2

private theorem dataFits (xs : List Bool) (s : Bool) :
    Fits (8*xs.length) (if s then neg (PacketOverlap.wave xs) else PacketOverlap.wave xs) := by
  intro i hi
  cases s <;> simp [neg,PacketOverlap.outside xs i hi]

private theorem box {l o i : Nat} {f : Wave} (fit : Fits l f) (nz : put o f i≠0) :
    o≤i ∧ i<o+l := by
  simp only [put,TentLoss.shift] at nz
  split at nz
  · contradiction
  · by_cases bad : l≤i-o
    · exact False.elim (nz (fit _ bad))
    · omega

theorem rowLive {o m d : Nat} (xs : List Bool) (s : Bool) (i : Nat) (len : xs.length=d)
    (nz : row o m d xs s i≠0) :
    (o≤i ∧ i<o+radius d) ∨ (o+4*span m d≤i ∧ i<o+4*span m d+radius d) := by
  unfold row plus at nz
  by_cases gate : put o (TentPacket.packet (16*d)) i=0
  · rw [gate,Int.zero_add] at nz
    have := box (dataFits xs s) nz
    unfold radius; omega
  · exact Or.inl (box (packetGood _).1 gate)

theorem rowSeparated (mp : 0<m) {o p : Nat} (xs ys : List Bool) (s t : Bool)
    (len : xs.length=d) (len' : ys.length=d) (u : o≤3*span m d) (v : p≤3*span m d)
    (dis : apart d o p) (i : Nat) : row o m d xs s i * row p m d ys t i=0 := by
  by_cases one : row o m d xs s i=0
  · rw [one,Int.zero_mul]
  by_cases two : row p m d ys t i=0
  · rw [two,Int.mul_zero]
  have a := rowLive xs s i len one
  have b := rowLive ys t i len' two
  have c := spanBound mp d
  unfold apart at dis
  omega

theorem rowGood (mp : 0<m) (o : Nat) (xs : List Bool) (s : Bool)
    (len : xs.length=d) (hi : o≤3*span m d) :
    Good (width m d) (E (16*d)+4*cnt xs) (row o m d xs s) := by
  have small := spanBound mp d
  unfold radius at small
  have room : 8*span m d≤width m d := by unfold span width; omega
  have data : Good (8*xs.length) (4*cnt xs)
      (if s then neg (PacketOverlap.wave xs) else PacketOverlap.wave xs) := by
    split
    · exact flipGood (waveGood xs).2
    · exact (waveGood xs).2
  apply plusGood
  · exact putGood (packetGood _).1 (packetGood _).2 (by omega)
  · exact putGood (dataFits xs s) data (by omega)
  · intro i
    by_cases off : put o (TentPacket.packet (16*d)) i=0
    · rw [off,Int.zero_mul]
    have := box (packetGood _).1 off
    simp [put,TentLoss.shift,show i<o+4*span m d by omega]

theorem redGood (A : Rows m d) (mp : 0<m) (k : Nat) (hk : k≤span m d) :
    Good (width m d) (mass A) (topWave A k) := by
  rw [← totalMass]
  apply mixGood _ _ _ _ (distinct m)
  · intro i _
    exact rowGood mp _ _ _ (A.len i) (leftBound d k i hk).2
  · intro i _ j _ neq
    exact rowSeparated mp _ _ _ _ (A.len i) (A.len j)
      (leftBound d k i hk).2 (leftBound d k j hk).2 (redApart d k i j hk neq)

theorem blueGood (B : Rows m d) (mp : 0<m) :
    Good (width m d) (mass B) (bottomWave B) := by
  rw [← totalMass]
  apply mixGood _ _ _ _ (distinct m)
  · intro j _
    exact rowGood mp _ _ _ (B.len j) (rightBound d j).2
  · intro i _ j _ neq
    exact rowSeparated mp _ _ _ _ (B.len i) (B.len j)
      (rightBound d i).2 (rightBound d j).2 (blueApart d i j neq)

private theorem rowTail {o : Nat} (mp : 0<m) (xs : List Bool) (s : Bool) (len : xs.length=d)
    (hi : o≤3*span m d) (i : Nat) (late : 12*span m d≤i) : row o m d xs s i=0 := by
  apply Classical.byContradiction
  intro nz
  have := rowLive xs s i len nz
  have := spanBound mp d
  omega

theorem wholeGood (B : Rows m d) (mp : 0<m) (hs : List Nat)
    (fits : 12*span m d+8*hs.sum ≤ width m d) :
    Good (width m d) (mass B+4*Packing.budget hs) (whole B hs) := by
  apply plusGood (blueGood B mp) (putGood (padGood hs).1 (padGood hs).2 fits)
  intro i
  by_cases early : i<12*span m d
  · simp [put,TentLoss.shift,early]
  have e : bottomWave B i=0 := mixZero _ _ _ (fun j _ =>
    rowTail mp _ _ (B.len j) (rightBound d j).2 i (by omega))
  rw [e,Int.zero_mul]

theorem allCross (A B : Rows m d) (mp : 0<m) (k : Nat) (hk : k≤span m d)
    (hs : List Nat) (p : Alignments.Pair m m) (uniq : ∀ q, close d k q → q=p) :
    dot (width m d) (topWave A k) (whole B hs) =
      score (both A B p) ((k:Int)-(center d p:Int)) := by
  have drop : dot (width m d) (topWave A k) (whole B hs) =
      dot (width m d) (topWave A k) (bottomWave B) := by
    unfold dot
    apply congrArg (TentLoss.total _)
    funext i
    by_cases early : i<12*span m d
    · simp [whole,plus,put,TentLoss.shift,early]
    have e : topWave A k i=0 := mixZero _ _ _ (fun j _ =>
      rowTail mp _ _ (A.len j) (leftBound d k j hk).2 i (by omega))
    rw [e,Int.zero_mul,Int.zero_mul]
  rw [drop]
  have sep (i : Fin m) (_ : i∈List.finRange m) (j : Fin m) (_ : j∈List.finRange m)
      (ne : (i,j)≠(p.1,p.2)) (w : Nat) : red A k i w*blue B j w=0 :=
    rowSeparated mp _ _ _ _ (A.len i) (B.len j) (leftBound d k i hk).2
      (rightBound d j).2 (farOther d k (i,j) hk (fun h => ne (uniq (i,j) h))) w
  unfold topWave bottomWave
  rw [mixCross _ _ _ _ _ p.1 p.2 (distinct _) (distinct _) (List.mem_ofFn.mpr ⟨_,rfl⟩)
    (List.mem_ofFn.mpr ⟨_,rfl⟩) sep]
  have c := crossRow (width m d) _ _ _ _ (both A B p) (bothLen A B p) mp
    (leftBound d k p.1 hk).1 (rightBound d p.2).1
    (leftBound d k p.1 hk).2 (rightBound d p.2).2 (by unfold span width; omega)
  have l : (both A B p).map Prod.fst=A.bits p.1 :=
    List.map_fst_zip (by rw [A.len,B.len]; exact Nat.le_refl _)
  have r : (both A B p).map Prod.snd=B.bits p.2 :=
    List.map_snd_zip (by rw [A.len,B.len]; exact Nat.le_refl _)
  rw [l,r,dist d k p hk] at c
  exact c
#print axioms redGood
#print axioms blueGood
#print axioms wholeGood
#print axioms allCross
end Placed
