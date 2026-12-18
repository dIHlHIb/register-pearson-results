import LocalShape
namespace RegisterLimit.Readout
open RegisterLimit.Weighted
variable {s t u v : List Row} {f g : Row} {x y a d z : Int} {b c : Bool}
variable {n m k : Nat}


variable {i j : Nat}

theorem Ordered.range (h : Ordered f) (l : i≤255) : 0≤coord f i ∧ coord f i≤4 := by
  have := h.2.1.symm l (j:=0) (by decide)
  have := h.2.1.symm l (j:=255) (by decide)
  have := h.2.2
  unfold widthEnd at *;unfold coord;unfold center10 at *
  omega

theorem Ordered.distinct (h : Ordered f) (l : i≤255) (e : j+52≤i) : coord f i≠coord f j := by
  obtain ⟨⟨a,z,p,_,r⟩,_⟩ := h
  have m := r i j l e
  intro eq
  rw [p _ 0 (by unfold coord center10 at eq;omega),z] at m;contradiction

theorem Ordered.palette (h : Ordered f) {a : Int → Bool}
    (p : ∀ x y, x%8=y%8 → a x=a y) (r : ∀ x y : Nat, x≤255 → y+52≤x → a (f.m x-f.m y)=false)
    {x : Int} (l : 1≤x) (u : x≤4) : a x=false := by
  have A := h.range (i:=52) (by decide)
  have B := h.range (i:=104) (by decide)
  have C := h.range (i:=156) (by decide)
  have D := h.range (i:=208) (by decide)
  have K (i : Nat) (t : i≤255) (v : 52≤i) : coord f i≠0 ∧ a (coord f i)=false := by
    have y := h.distinct (j:=0) t v
    rw [show coord f 0=0 by unfold coord center10;rw [Int.sub_self];decide] at y
    exact ⟨y,by rw [p _ (f.m i-f.m 0) (by unfold coord center10;omega),r i 0 t v]⟩
  have U := K 52 (by decide) (by decide)
  have V := K 104 (by decide) (by decide)
  have W := K 156 (by decide) (by decide)
  have Z := K 208 (by decide) (by decide)
  have := h.distinct (i:=104) (j:=52) (by decide) (by decide)
  have := h.distinct (i:=156) (j:=52) (by decide) (by decide)
  have := h.distinct (i:=156) (j:=104) (by decide) (by decide)
  have := h.distinct (i:=208) (j:=52) (by decide) (by decide)
  have := h.distinct (i:=208) (j:=104) (by decide) (by decide)
  have := h.distinct (i:=208) (j:=156) (by decide) (by decide)
  have alt : x=coord f 52 ∨ x=coord f 104 ∨ x=coord f 156 ∨ x=coord f 208 := by omega
  rcases alt with rfl|rfl|rfl|rfl
  · exact U.2
  · exact V.2
  · exact W.2
  exact Z.2

theorem Ordered.up (h : Ordered f) (l : i≤255) (e : j+52≤i) : coord f j<coord f i := by
  have := h.range l
  have := h.range (i:=j) (by omega)
  have ne := h.distinct l e
  obtain ⟨a,z,p,d,r⟩ := h.1
  have c := r _ _ l e
  apply Int.lt_of_not_ge
  intro no
  have pp := h.palette p r (x:=4) (by decide) (by decide)
  have m := d (coord f i-coord f j)
  rw [z,pp,p _ (f.m i-f.m j) (by unfold coord center10;omega),c] at m
  have b := h.distinct (j:=0) l (by omega)
  rw [show coord f 0=0 by unfold coord center10;rw [Int.sub_self];decide] at b
  rw [h.palette p r (by omega) (by omega)] at m
  contradiction

theorem Ordered.band (h : Ordered f) (l : i≤255) :
    (52≤i → 1≤coord f i) ∧ (104≤i → 2≤coord f i) ∧
    (156≤i → 3≤coord f i) ∧ (208≤i → 4≤coord f i) ∧
    (i≤47 → coord f i≤0) ∧ (i≤99 → coord f i≤1) ∧
    (i≤151 → coord f i≤2) ∧ (i≤203 → coord f i≤3) := by
  have a := h.up (j:=0) (i:=52) (by decide) (by decide)
  have b := h.up (j:=52) (i:=104) (by decide) (by decide)
  have c := h.up (j:=104) (i:=156) (by decide) (by decide)
  have d := h.up (j:=203) (i:=255) (by decide) (by decide)
  have e := h.up (j:=151) (i:=203) (by decide) (by decide)
  have g := h.up (j:=99) (i:=151) (by decide) (by decide)
  have := h.range (i:=0) (by decide)
  have := h.range (i:=255) (by decide)
  refine ⟨fun p => ?_,fun p => ?_,fun p => ?_,fun p => ?_,fun p => ?_,fun p => ?_,fun p => ?_,fun p => ?_⟩
  · have := h.up (j:=0) l p;omega
  · have := h.up (j:=52) l p;omega
  · have := h.up (j:=104) l p;omega
  · have := h.up (j:=156) l p;omega
  · have := h.up (j:=i) (i:=99) (by decide) (by omega);omega
  · have := h.up (j:=i) (i:=151) (by decide) (by omega);omega
  · have := h.up (j:=i) (i:=203) (by decide) (by omega);omega
  have := h.up (j:=i) (i:=255) (by decide) (by omega);omega


#print axioms Ordered.band
end RegisterLimit.Readout
