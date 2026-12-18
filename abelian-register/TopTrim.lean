import StackChoice
namespace RegisterLimit.Readout
open RegisterLimit.Weighted
variable {s t u v : List Row} {f g : Row} {x y a d z : Int} {b c : Bool}
variable {n m k : Nat}


def Trim (f : Row) (e : Int) (b : Bool) :=
  Bid [f] (4-e) (xor (flip f) b) (204-52*e)

theorem Ordered.top (h : Ordered f) : Bid [f] 4 (flip f) 255 := by
  have a : coord f 255=4 := h.2.2
  have b : coord f 0=0 := by unfold coord center10;rw [Int.sub_self];decide
  exact Bid.single (i:=255) (j:=0) (by decide) (by decide) (by omega) rfl (by decide)

theorem Ordered.none (h : Ordered f) : Trim f 0 false := by
  unfold Trim;rw [Bool.xor_false];exact h.top.down (by decide)

theorem Ordered.trimLow (h : Ordered f) {i : Nat} (u : i≤255)
    (l : coord f i≤2) : Trim f (coord f i) (xor (f.bit i) (f.bit 0)) := by
  have a : coord f 255=4 := h.2.2
  have := h.band u;have := h.range u
  exact Bid.single (i:=255) (j:=i) (by decide) u (by omega)
    (by unfold flip;cases f.bit 255 <;> cases f.bit i <;> cases f.bit 0 <;> rfl) (by omega)

theorem Ordered.trimHigh (h : Ordered f) {i : Nat} (u : i≤255)
    (l : 2≤coord f i) : Trim f (4-coord f i) (xor (f.bit i) (f.bit 255)) := by
  have a : coord f 0=0 := by unfold coord center10;rw [Int.sub_self];decide
  have := h.band u;have := h.range u
  exact Bid.single (i:=i) (j:=0) u (by decide) (by omega)
    (by unfold flip;cases f.bit 255 <;> cases f.bit i <;> cases f.bit 0 <;> rfl) (by omega)

theorem Ordered.trimOne (h : Ordered f) : ∃ b, Trim f 1 b := by
  have m := h.band (i:=52) (by decide)
  have u := h.trimLow (i:=52) (by decide) (by omega)
  rw [show coord f 52=1 by omega] at u
  exact ⟨_,u⟩

theorem Ordered.trimTwo (h : Ordered f) : ∃ b, Trim f 2 b := by
  have m := h.band (i:=104) (by decide)
  have u := h.trimLow (i:=104) (by decide) (by omega)
  rw [show coord f 104=2 by omega] at u
  exact ⟨_,u⟩

theorem levelFlags (h : Ordered f) (k : Bool)
    (law : ∀ e b, 0≤e → e≤2 → Trim f e b → b=wire k e) :
    ∀ i, i≤255 → xor (f.bit i) (f.bit 0)=wire k (coord f i) := by
  have p (i : Nat) (v : i≤255) (u : coord f i≤2) :
      xor (f.bit i) (f.bit 0)=wire k (coord f i) :=
    law _ _ (h.range v).1 u (h.trimLow v u)
  have q (i : Nat) (v : i≤255) (u : 2≤coord f i) :
      xor (f.bit i) (f.bit 255)=wire k (coord f i) := by
    have t := h.range v
    have r := law _ _ (by omega : 0≤4-coord f i) (by omega) (h.trimHigh v u)
    rw [show wire k (4-coord f i)=wire k (coord f i) by
      unfold wire;rw [show (4-coord f i)%2=coord f i%2 by omega]] at r
    exact r
  have a := h.band (i:=104) (by decide)
  have m := (q 104 (by decide) (by omega)).trans (p 104 (by decide) (by omega)).symm
  have j : f.bit 255=f.bit 0 := by
    revert m;cases f.bit 255 <;> cases f.bit 0 <;> cases f.bit 104 <;> decide
  intro i v
  by_cases l : coord f i≤2
  · exact p i v l
  rw [←j];exact q i v (by omega)

theorem Ordered.byTrim (h : Ordered f) (k : Bool)
    (law : ∀ e b, 0≤e → e≤2 → Trim f e b → b=wire k e) : Regular k f := by
  obtain ⟨t⟩ := h.cuts
  have r := levelFlags h k law
  have a (i) (u : i≤4) : t.tag i=false := by
    have x := r _ (t.hi i u).1;have y := r _ (t.lo i u).1
    rw [(t.hi i u).2] at x;rw [(t.lo i u).2] at y
    unfold Cuts.tag
    rw [joinBit x (flipBit y),Bool.xor_self]
  have z : Chosen false f := by
    obtain ⟨b,u⟩ := t.someCell
    by_cases p : b=false
    · rwa [p] at u
    have l : ∃ i, i≤4 ∧ t.slack i=0 := by
      apply Classical.byContradiction;intro n
      have y (i : Nat) (l : i≤4) : 1≤t.slack i :=
        Int.le_of_not_gt (fun k => n ⟨i,l,by have := t.nonneg i l;omega⟩)
      have := y 0 (by decide);have := y 1 (by decide);have := y 2 (by decide)
      have := y 3 (by decide);have := y 4 (by decide);have := t.sum;omega
    obtain ⟨i,y,v⟩ := l
    rw [show false=t.tag i from (a i y).symm]
    exact (t.cell i y).down (by omega)
  have S : Stable t false k := by
    refine ⟨z,?_,fun i _ y => a i (by omega),fun i y _ => a i y⟩
    intro i y
    have x := t.hi i (by omega);have w := t.lo (i+1) (by omega)
    unfold Cuts.back
    rw [joinBit (r _ x.1) (flipBit (r _ w.1)),x.2,w.2,Int.natCast_add,wireAdd]
    simp [wire]
  exact ⟨_,S.stock⟩


#print axioms Ordered.byTrim
end RegisterLimit.Readout
