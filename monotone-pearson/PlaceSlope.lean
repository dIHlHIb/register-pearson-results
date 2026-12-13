import WindowBasis
import PlaceSteps
import PlaceMix
import PlaceAtoms

namespace Placed

/- An interval describes adjacent sample pairs by their left index. The
   initial zero of each packet makes a pair ending at its origin inactive. -/
private def meets (o l i : Nat) := o≤i ∧ i<o+l
private def silent (f : Wave) (i : Nat) := f i=0 ∧ f (i+1)=0

private theorem offPair {f : Wave} {o l i : Nat} (initial : f 0=0)
    (fit : Fits l f) (miss : ¬meets o l i) : silent (put o f) i := by
  have point (j : Nat) (h : j≤o ∨ o+l≤j) : put o f j=0 := by
    by_cases hj : j<o
    · simp [put,TentLoss.shift,hj]
    · simp only [put,TentLoss.shift,if_neg hj]
      rcases h with le|ge
      · simpa [show j-o=0 by omega] using initial
      · exact fit _ (by omega)
  unfold meets at miss
  exact ⟨point _ (by omega),point _ (by omega)⟩

private def signedWave (xs : List Bool) (s : Bool) : Wave :=
  if s then neg (PacketOverlap.wave xs) else PacketOverlap.wave xs

private theorem dataGentle (xs : List Bool) (s : Bool) : Gentle (signedWave xs s) := by
  have h := waveGentle xs
  cases s with
  | false => exact h
  | true =>
    refine ⟨by simp [signedWave,neg,h.1],?_⟩
    intro i
    have e := h.2 i
    simp [signedWave,neg]
    omega

private theorem dataFit {d : Nat} (xs : List Bool) (len : xs.length=d) (s : Bool) :
    Fits (radius d) (signedWave xs s) := by
  intro i hi
  unfold radius at hi
  have z := PacketOverlap.outside xs i (by omega)
  cases s <;> simp [signedWave,neg,z]

private def rowMeets (m d o i : Nat) :=
  meets o (radius d) i ∨ meets (o+4*span m d) (radius d) i

private theorem rowOff {m d o i : Nat} (xs : List Bool) (len : xs.length=d) (s : Bool)
    (miss : ¬rowMeets m d o i) : silent (row o m d xs s) i := by
  have g := offPair (packetGentle (16*d)).1 (packetGood (16*d)).1 (fun h => miss (Or.inl h))
  have x := offPair (dataGentle xs s).1 (dataFit xs len s) (fun h => miss (Or.inr h))
  change silent (plus (put o _) (put (o+4*span m d) (signedWave xs s))) i
  exact ⟨by simp [plus,g.1,x.1],by simp [plus,g.2,x.2]⟩

private theorem rowGentle {m d : Nat} (mp : 0<m) (o : Nat) (xs : List Bool)
    (len : xs.length=d) (s : Bool) : Gentle (row o m d xs s) := by
  apply plusGentle (putGentle _ (packetGentle _)) (putGentle _ (dataGentle xs s))
  intro i
  have h := spanBound mp d
  by_cases hit : meets o (radius d) i
  · right
    apply offPair (dataGentle xs s).1 (dataFit xs len s)
    unfold meets at *
    omega
  · exact Or.inl (offPair (packetGentle _).1 (packetGood _).1 hit)

private theorem onlyOne {m d o p i : Nat} (mp : 0<m) (ol : span m d≤o ∧ o≤3*span m d)
    (pl : span m d≤p ∧ p≤3*span m d) (ap : apart d o p) (x : rowMeets m d o i) :
    ¬rowMeets m d p i := by
  have e := spanBound mp d
  unfold rowMeets meets at *
  unfold apart at ap
  omega

private theorem mixGentle {α : Type} (xs : List α) (f : α → Wave) (nd : xs.Nodup)
    (each : ∀ a, a∈xs → Gentle (f a))
    (sep : ∀ a, a∈xs → ∀ b, b∈xs → a≠b → ∀ i, silent (f a) i ∨ silent (f b) i) :
    Gentle (mix xs f) := by
  induction xs with
  | nil => exact ⟨rfl,fun _ => by change -1≤(0:Int)-0 ∧ (0:Int)-0≤1; decide⟩
  | cons a xs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    have tail := ih rest (fun b hb => each b (by simp [hb]))
      (fun b hb c hc => sep b (by simp [hb]) c (by simp [hc]))
    apply plusGentle (each a (by simp)) tail
    intro i
    by_cases z : silent (f a) i
    · exact Or.inl z
    · have off (b : α) (hb : b∈xs) : silent (f b) i :=
        (sep a (by simp) b (by simp [hb]) (by intro eq; exact fresh (eq ▸ hb)) i).resolve_left z
      exact Or.inr ⟨mixZero xs f i (fun b hb => (off b hb).1),
        mixZero xs f (i+1) (fun b hb => (off b hb).2)⟩

private theorem familyGentle {m d : Nat} (A : Rows m d) (mp : 0<m)
    (o : Fin m → Nat) (s : Bool) (loc : ∀ j, span m d≤o j ∧ o j≤3*span m d)
    (separate : ∀ a b, a≠b → apart d (o a) (o b)) :
    Gentle (mix (List.finRange m) (fun a => row (o a) m d (A.bits a) s)) := by
  apply mixGentle _ _ (distinct m) (fun a _ => rowGentle mp _ _ (A.len a) s)
  intro a _ b _ ab i
  by_cases h : rowMeets m d (o a) i
  · exact Or.inr (rowOff _ (A.len b) s (onlyOne mp (loc a) (loc b) (separate a b ab) h))
  · exact Or.inl (rowOff _ (A.len a) s h)

private theorem upperGentle {m d : Nat} (A : Rows m d) (mp : 0<m) :
    Gentle (topWave A 0) :=
  familyGentle A mp _ false (fun a => leftBound d 0 a (Nat.zero_le _))
    (fun a b => redApart d 0 a b (Nat.zero_le _))

private theorem lowerGentle {m d : Nat} (B : Rows m d) (hs : List Nat) (mp : 0<m) :
    Gentle (whole B hs) := by
  have hbottom : Gentle (bottomWave B) :=
    familyGentle B mp _ true (fun b => rightBound d b) (fun a b => blueApart d a b)
  apply plusGentle hbottom (putGentle _ (padGentle hs))
  intro i
  by_cases hi : i<12*span m d
  · right
    exact offPair (padGentle hs).1 (padGood hs).1 (by unfold meets; omega)
  · left
    have zero (j : Fin m) : silent (blue B j) i := by
      apply rowOff _ (B.len j) true
      have hb := rightBound d j
      have ht := spanBound mp d
      unfold rowMeets meets
      omega
    exact ⟨mixZero _ _ i (fun b _ => (zero b).1),mixZero _ _ (i+1) (fun b _ => (zero b).2)⟩

private theorem rampSlope (f : Wave) (smooth : Gentle f) (i : Nat) :
    let u := fun j : Int => 4*j+1+ext f j
    3≤u ((i:Int)+1)-u i ∧ u ((i:Int)+1)-u i≤5 := by
  have step := smooth.2 i
  dsimp only [ext]
  rw [show ((i:Int)+1).toNat=i+1 by omega, show (i:Int).toNat=i by rfl]
  omega

theorem textSlope {m d : Nat} (A : Rows m d) (mp : 0<m) (i : Nat) :
    3≤text A ((i:Int)+1)-text A i ∧ text A ((i:Int)+1)-text A i≤5 :=
  rampSlope _ (upperGentle A mp) i

theorem patternSlope {m d : Nat} (B : Rows m d) (hs : List Nat) (mp : 0<m) (i : Nat) :
    3≤pattern B hs ((i:Int)+1)-pattern B hs i ∧ pattern B hs ((i:Int)+1)-pattern B hs i≤5 :=
  rampSlope _ (lowerGentle B hs mp) i

theorem nonnegativeSlopes {m d : Nat} (A B : Rows m d) (hs : List Nat) (mp : 0<m)
    (i : Int) (hi : 0≤i) :
    (3≤text A (i+1)-text A i ∧ text A (i+1)-text A i≤5) ∧
    (3≤pattern B hs (i+1)-pattern B hs i ∧ pattern B hs (i+1)-pattern B hs i≤5) := by
  obtain ⟨j,rfl⟩ := Int.eq_ofNat_of_zero_le hi
  exact ⟨textSlope A mp j,patternSlope B hs mp j⟩

#print axioms nonnegativeSlopes
end Placed
