import ShapeOrder
namespace RegisterLimit.Readout
open RegisterLimit.Weighted
variable {s t u v : List Row} {f g : Row} {x y a d z : Int} {b c : Bool}
variable {n m k : Nat}


structure Cuts (f : Row) where
  L : Nat → Nat
  H : Nat → Nat
  lo : ∀ i, i≤4 → L i≤255 ∧ coord f (L i)=i
  hi : ∀ i, i≤4 → H i≤255 ∧ coord f (H i)=i
  first : L 0=0
  last : H 4=255
  adj : ∀ i, i≤3 → H i+1=L (i+1)
  len : ∀ i, i≤4 → L i+47≤H i ∧ H i≤L i+51

theorem Ordered.cuts (h : Ordered f) : Nonempty (Cuts f) := by
  have atPos (j : Nat) : ∃ i, i≤255 ∧ j≤coord f i ∨ 4<j := by
    refine ⟨255,?_⟩
    have := h.band (i:=255) (by decide);omega
  let L := fun (j : Nat) => Classical.choose (RegisterLower.least
    (fun i => i≤255 ∧ j≤coord f i ∨ 4<j) _ (Classical.choose_spec (atPos j)))
  let H := fun j => if j=4 then 255 else L (j+1)-1
  have low (j : Nat) (l : j≤4) : L j≤255 ∧ j≤coord f (L j) := by
    have e := (Classical.choose_spec (RegisterLower.least
      (fun i => i≤255 ∧ j≤coord f i ∨ 4<j) _ (Classical.choose_spec (atPos j)))).1
    exact e.resolve_right (by omega)
  have below (j i : Nat) (l : i≤255) (m : j≤coord f i) : L j≤i :=
    (Classical.choose_spec (RegisterLower.least
      (fun i => i≤255 ∧ j≤coord f i ∨ 4<j) _ (Classical.choose_spec (atPos j)))).2 i (.inl ⟨l,m⟩)
  have bnd (j : Nat) (l : j≤4) : L j≤52*j ∧ 52*j≤L j+4 := by
    have u := low j l
    have w := h.band u.1
    have z := h.band (i:=52*j) (by omega)
    have := h.range (i:=52*j) (by omega)
    exact ⟨below _ _ (by omega) (by omega),by omega⟩
  have a := bnd 0 (by decide)
  have b := bnd 4 (by decide)
  have len (i : Nat) (u : i≤4) : L i+47≤H i ∧ H i≤L i+51 := by
    have B := bnd i u
    have l : H i≤255 := by
      unfold H;split
      · omega
      have := bnd (i+1) (by omega);omega
    have le : L i+47≤H i := by
      unfold H;split
      · omega
      have := bnd (i+1) (by omega);omega
    have C : coord f (H i)≤i := by
      unfold H;split
      · have := h.range (i:=255) (by decide);omega
      have n := bnd (i+1) (by omega)
      apply Int.le_of_not_gt;intro bad
      have := below (i+1) (L (i+1)-1) (by omega) (by omega)
      omega
    have m := low i u
    exact ⟨le,by apply Nat.le_of_not_gt;intro no;have := h.up (j:=L i) l (by omega);omega⟩
  refine ⟨L,H,?_,?_,by omega,by simp [H],?_,len⟩
  · intro i l
    have p := low i l
    have := bnd i l
    have := h.band p.1;have := h.range p.1
    exact ⟨p.1,by omega⟩
  · intro i l
    unfold H;split
    · have := h.range (i:=255) (by decide)
      have := h.band (i:=255) (by decide);omega
    have y := bnd (i+1) (by omega)
    have := h.range (i:=L (i+1)-1) (by omega)
    have := h.band (i:=L (i+1)-1) (by omega)
    have p : coord f (L (i+1)-1)≤i := by
      apply Int.le_of_not_gt;intro bad
      have := below (i+1) (L (i+1)-1) (by omega) (by omega);omega
    omega
  intro i l
  have := bnd (i+1) (by omega)
  unfold H;split <;> omega

namespace Cuts
variable (C : Cuts f)
def slack (i : Nat) : Int := 51+C.L i-(C.H i:Int)
def tag (i : Nat) := xor (f.bit (C.H i)) (f.bit (C.L i))

theorem nonneg (i : Nat) (l : i≤4) : 0≤C.slack i ∧ C.slack i≤4 := by
  have := C.len i l
  unfold slack;omega

theorem sum : C.slack 0+C.slack 1+C.slack 2+C.slack 3+C.slack 4=4 := by
  have := C.first;have := C.last
  have := C.adj 0 (by decide);have := C.adj 1 (by decide)
  have := C.adj 2 (by decide);have := C.adj 3 (by decide)
  simp only [Nat.reduceAdd] at *
  unfold slack;omega
end Cuts


#print axioms Ordered.cuts
end RegisterLimit.Readout
