import TapExact
namespace RegisterLimit.Readout.Cut
open RegisterLimit.Weighted RegisterLimit.Binary
variable {s t u v : List Row} {f g : Row} {x y a d z M w r : Int} {b c : Bool}
variable {n m k i j Q : Nat}

open Slope.Grid
def Sized (f : Row) := ∃ g, Ordered g ∧ f=⟨coord g,g.bit⟩
def Still (f : Row) := f.m 100=f.m 103 ∧ f.bit 100=f.bit 103

theorem Sized.taps (p : Sized f) : Taps f 2 := by
  obtain ⟨f,h,rfl⟩ := p
  intro j l u
  apply Classical.byContradiction
  intro k
  have a (i : Nat) (e : edge i j) : coord f i=coord f (i+2^j) :=
    Classical.byContradiction (fun m => k ⟨_,e,fun x _ => m x⟩)
  rcases show j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 by omega with h|h|h|h|h|h <;> subst j
  · have := h.range (i:=0) (by decide)
    have := h.range (i:=253) (by decide)
    have : coord f 0=coord f 4 := a _ (by decide)
    have : coord f 49=coord f 53 := a _ (by decide)
    have := h.up (j:=0) (i:=53) (by decide) (by decide)
    have : coord f 98=coord f 102 := a _ (by decide)
    have := h.up (j:=49) (i:=102) (by decide) (by decide)
    have : coord f 147=coord f 151 := a _ (by decide)
    have := h.up (j:=98) (i:=151) (by decide) (by decide)
    have : coord f 200=coord f 204 := a _ (by decide)
    have := h.up (j:=147) (i:=204) (by decide) (by decide)
    have : coord f 249=coord f 253 := a _ (by decide)
    have := h.up (j:=200) (i:=253) (by decide) (by decide)
    omega
  · have := h.band (i:=96) (by decide)
    have := h.band (i:=104) (by decide)
    have : coord f 96=coord f 104 := a _ (by decide)
    omega
  · have := h.band (i:=36) (by decide)
    have := h.band (i:=52) (by decide)
    have : coord f 36=coord f 52 := a _ (by decide)
    omega
  · have := h.band (i:=20) (by decide)
    have := h.band (i:=52) (by decide)
    have : coord f 20=coord f 52 := a _ (by decide)
    omega
  · have := h.band (i:=0) (by decide)
    have := h.band (i:=64) (by decide)
    have : coord f 0=coord f 64 := a _ (by decide)
    omega
  · have := h.band (i:=0) (by decide)
    have := h.band (i:=128) (by decide)
    have : coord f 0=coord f 128 := a _ (by decide)
    omega

theorem Sized.high (p : Sized f) : Need f 2 := by
  refine ⟨p.taps,?_,fun z => by contradiction⟩
  obtain ⟨f,h,rfl⟩ := p
  intro i j l u e _
  exact Nat.le_of_not_gt (fun v => h.distinct l (by omega) e)

theorem tag (f : Row) (l : i≤255) (u : j≤255) (e : f.m i-f.m j=d) (v : x≤(i:Int)-j) :
    Offer [f] d (xor (f.bit i) (f.bit j)) x := ⟨_,e ▸ Delta.one f l u,v⟩

theorem Sized.ends (p : Sized f) : f.m 0=0 ∧ f.m 255=4 := by
  obtain ⟨f,h,rfl⟩ := p
  change coord f 0=0 ∧ coord f 255=4
  have := h.range (i:=0) (by decide)
  have := h.range (i:=255) (by decide)
  have := h.band (i:=0) (by decide)
  have := h.band (i:=255) (by decide)
  omega

theorem Sized.spare (p : Sized f) :
    ∃ b c, Offer [f] 0 b 51 ∧ Offer [f] 4 c 255 := by
  obtain ⟨l,u⟩ := p.ends
  suffices ∃ b, Offer [f] 0 b 51 from
    ⟨_,_,this.choose_spec,tag f (i:=255) (j:=0) (by decide) (by decide) (by omega) (by decide)⟩
  apply Classical.byContradiction;intro k
  have a (i j : Nat) (b : i≤255) (r : j+51≤i) : f.m i≠f.m j :=
    fun x => k ⟨_,tag f (i:=i) (j:=j) b (by omega) (by omega) (by omega)⟩
  have g (i : Nat) (b : i≤255) : 0≤f.m i ∧ f.m i≤4 ∧ (i≤99 → f.m i≤1) ∧ (i≤151 → f.m i≤2) ∧ (i≤203 → f.m i≤3) := by
    obtain ⟨f,h,rfl⟩ := p
    exact ⟨(h.range b).1,(h.range b).2,(h.band b).2.2.2.2.2⟩
  have := a 51 0 (by decide) (by decide)
  have := g 51 (by decide)
  have := a 102 51 (by decide) (by decide)
  have := g 102 (by decide)
  have := a 102 0 (by decide) (by decide)
  have := a 153 102 (by decide) (by decide)
  have := g 153 (by decide)
  have := a 153 51 (by decide) (by decide)
  have := a 204 153 (by decide) (by decide)
  have := g 204 (by decide)
  have := a 204 102 (by decide) (by decide)
  have := a 255 204 (by decide) (by decide)
  have := a 204 51 (by decide) (by decide)
  have := a 153 0 (by decide) (by decide)
  have := a 204 0 (by decide) (by decide)
  have := a 255 153 (by decide) (by decide)
  omega

#print axioms Sized.high
end RegisterLimit.Readout.Cut
