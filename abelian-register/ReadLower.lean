import ReadRow
namespace Slope.Grid
open UniqueSum UniqueSum.Group RegisterLower Counting
variable {G : Type} [Group G] {d : G} {e : Code G} {dec : G → Nat}
  {n i j x y k m h r D : Nat}
variable {b : Mask} {f : Nat → G}


variable {z : Nat → Mask}

theorem allThree (a : ∀ i, i<256 → 3≤costBits (z i)) : 768≤reads z 256 := by
  have := Counting.mono 256 (fun _ => 3) (fun i => costBits (z i)) a
  rw [Counting.const] at this
  exact this

theorem readPlateau (w : Register.Works 256 255 3968 e dec) (a : Reads 256 z e dec)
    (size : (elems (G:=G)).length ≤ 2017) : 768≤reads z 256 := by
  obtain ⟨f,w,p⟩ := restrictBits a w
  have order : 8<(elems (G:=G)).length := by
    have := Register.fits (M:=(elems (G:=G)).length) (D:=3968) (n:=255) (t:=256) ⟨G,inferInstance,rfl,_,_,w⟩
    omega
  have ph (c : PhaseCode 256 255 7 31 f) : 768≤reads z 256 := by
    obtain ⟨d,h,gen,small,form,_⟩ := c
    exact allThree (fun i hi => phaseThree (p i) gen order (small i hi) (form i hi))
  by_cases u : (elems (G:=G)).length≤2016
  · exact ph ((classification u).mp ⟨_,w⟩)
  rcases (crossByte (e:=f) (by omega)).mp ⟨_,w⟩ with c|⟨d,ρ,c,gen,lo,hi,_,t⟩
  · exact ph c
  exact allThree (fun i hi' => crossThree (p i) gen order lo hi (t i hi'))

theorem readSloped (w : Register.Works 256 255 (3584+12*k) e dec) (a : Reads 256 z e dec)
    (pos : 0<k) (room : k<32) (size : (elems (G:=G)).length+k=2049) :
    2048≤reads z 256+5*k := by
  obtain ⟨f,w,p⟩ := restrictBits a w
  obtain ⟨d,c,gen,total,row⟩ := (slopeClassification (e:=f) (t:=256) (K:=k)
    (by decide) pos (by omega) (by omega)).mp ⟨_,w⟩
  have order : 8<(elems (G:=G)).length := by omega
  have fee (i) (hi : i<256) : 5*c i≤32+costBits (z i) := by
    have r := row i hi
    obtain ⟨h,q,o,_⟩ := row i hi
    rcases o with u|u
    · have : CrossRow d 28 (f i) (c i) := by
        obtain ⟨h,q,o,m⟩ := r
        refine ⟨h,q,by omega,?_⟩
        intro x hx
        obtain ⟨s,t,v,w⟩ := m x hx
        exact ⟨s,t,by omega,w⟩
      have := crossThree (p i) gen order (by decide) (by decide) this
      omega
    rw [u.1] at r
    have := highEight (p i) gen order r
    omega
  have m := Counting.mono 256 (fun i => 5*c i) (fun i => 32+costBits (z i)) fee
  rw [Counting.scale,Counting.add,Counting.const] at m
  unfold reads
  omega

theorem readTop (w : Register.Works 256 255 3584 e dec) (a : Reads 256 z e dec)
    (size : (elems (G:=G)).length=2049) : 2048≤reads z 256 := by
  obtain ⟨f,w,p⟩ := restrictBits a w
  obtain ⟨d,gen,t⟩ := (topByte size).mp ⟨_,w⟩
  have order : 8<(elems (G:=G)).length := by omega
  have fee (i) (hi : i<256) : 8≤costBits (z i) := by
    rcases t with r|⟨v,lim,r⟩
    · exact highEight (p i) gen order (r i hi)
    exact halfEight (p i) gen order (Nat.le_trans (Counting.single _ _ v hi) lim) (r i hi)
  have := Counting.mono 256 (fun _ => 8) (fun i => costBits (z i)) fee
  rw [Counting.const] at this
  exact this

#print axioms readPlateau
#print axioms readSloped
#print axioms readTop

end Slope.Grid
