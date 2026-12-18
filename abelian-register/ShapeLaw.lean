import ShapeEdges
namespace RegisterLimit.Readout
open RegisterLimit.Weighted
variable {s t u v : List Row} {f g : Row} {x y a d z : Int} {b c : Bool}
variable {n m k : Nat}


variable {C : Cuts f}
theorem Stable.four (h : Stable C b c) : Bid [f] 4 b 204 := by
  have t := h.between 0 4 (by decide) (by decide)
  rw [show wire c (((4:Nat):Int)-((0:Nat):Int))=false by rfl,Bool.xor_false] at t
  have n : C.tag 0=b ∨ C.tag 4=b := by
    have := C.sum;have := C.nonneg 1 (by decide);have := C.nonneg 2 (by decide)
    have := C.nonneg 3 (by decide)
    by_cases l : C.slack 0≤2
    · exact .inl (h.normal 0 (by decide) l)
    exact .inr (h.normal 4 (by decide) (by omega))
  have r : xor (f.bit (C.H 4)) (f.bit (C.L 0))=b ∨
      xor (f.bit (C.L 4)) (f.bit (C.L 0))=b ∨ xor (f.bit (C.H 4)) (f.bit (C.H 0))=b := by
    unfold Cuts.tag at n
    revert n t
    cases b <;> cases f.bit (C.H 0) <;> cases f.bit (C.H 4) <;>
      cases f.bit (C.L 4) <;> cases f.bit (C.L 0) <;> decide
  have := C.first;have := C.last
  have := C.len 0 (by decide);have := C.len 4 (by decide)
  have a := C.lo 0 (by decide);have u := C.lo 4 (by decide)
  have z := C.hi 0 (by decide);have v := C.hi 4 (by decide)
  rcases r with r|r|r
  · exact Bid.single v.1 a.1 (by rw [v.2,a.2];omega) r (by omega)
  · exact Bid.single u.1 a.1 (by rw [u.2,a.2];omega) r (by omega)
  exact Bid.single v.1 z.1 (by rw [v.2,z.2];omega) r (by omega)

theorem Stable.two (h : Stable C b c) : Bid [f] 2 b 151 := by
  have t := h.edgeAny 1 3 (by decide) (by decide) (h.middle 1 (by decide) (by decide))
    (h.middle 3 (by decide) (by decide))
  rw [show wire c (((3:Nat):Int)-((1:Nat):Int))=false by rfl,Bool.xor_false] at t
  have x := C.hi 3 (by decide);have y := C.lo 1 (by decide)
  have := C.diff 1 (by decide)
  have := C.diff 4 (by decide)
  have : C.H 3+1=C.L 4 := C.adj 3 (by decide)
  exact Bid.single x.1 y.1 (by rw [x.2,y.2];omega) t (by omega)

theorem Stable.bonus (h : Stable C b c) :
    Bid [f] 1 (xor b c) 102 ∨
    ∀ i : Nat, 1≤i → i≤4 → Bid [f] (-(i:Int)) (xor b (wire c i)) (51-51*i-(i:Int)%2) := by
  by_cases p : ∃ i, i≤3 ∧ C.slack i+C.slack (i+1)≤1
  · obtain ⟨i,l,q⟩ := p
    exact .inl ((h.forward i l (by omega)).down (by omega))
  have a (i : Nat) (l : i≤3) : 2≤C.slack i+C.slack (i+1) :=
    Int.le_of_not_gt (fun k => p ⟨i,l,by omega⟩)
  have := C.nonneg 0 (by decide);have := C.nonneg 2 (by decide);have := C.nonneg 4 (by decide)
  have := a 0 (by decide);have := a 1 (by decide);have := a 2 (by decide);have := a 3 (by decide)
  have := C.sum
  have := C.first;have := C.adj 0 (by decide);have := C.adj 1 (by decide)
  have := C.adj 2 (by decide);have := C.adj 3 (by decide)
  simp only [Nat.reduceAdd] at *
  right;intro i l u
  have e := h.between 0 i l u
  simp only [Int.natCast_zero,Int.sub_zero] at e
  have x := C.hi 0 (by decide);have y := C.lo i u
  refine Bid.single x.1 y.1 (by rw [x.2,y.2];omega) e ?_
  unfold Cuts.slack at *
  rcases show i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega with rfl|rfl|rfl|rfl <;> omega

structure Stock (f : Row) (b : Bool) : Prop where
  zero : Bid [f] 0 b 51
  one : Bid [f] 1 b 101
  pair : Bid [f] 1 b 102 ∨ Bid [f] 2 b 153
  two : Bid [f] 2 b 151
  full : Bid [f] 4 b 204
  bonus : Bid [f] 1 b 102 ∨ ∀ i : Nat, 1≤i → i≤4 → Bid [f] (-(i:Int)) b (51-51*i-(i:Int)%2)
  reach : ∀ i : Nat, 1≤i → i≤4 → Bid [f] (-(i:Int)) b (51-52*i) ∧ Bid [f] (i:Int) b 0

def Regular (c : Bool) (f : Row) := ∃ b, Stock (shear c f) b

theorem Stable.stock (h : Stable C b c) : Stock (shear c f) b := by
  have aux (d v : Int) (p : Bid [f] d (xor b (wire c d)) v) : Bid [shear c f] d b v := by
    simpa using p.shear c
  refine ⟨aux _ _ (by simpa [wire] using h.zero),
    aux _ _ h.one,?_,aux _ _ (by simpa [wire] using h.two),aux _ _ (by simpa [wire] using h.four),?_,?_⟩
  · rcases h.double with a|a
    · exact .inl (aux _ _ a)
    exact .inr (aux _ _ (by simpa [wire] using a))
  · rcases h.bonus with a|a
    · exact .inl (aux _ _ a)
    right;intro i l u
    have d : wire c (-(i:Int))=wire c i := by unfold wire;rw [show (-(i:Int))%2=i%2 by omega]
    exact aux _ _ (by rw [d];exact a i l u)
  intro i l u
  have d : wire c (-(i:Int))=wire c i := by unfold wire;rw [show (-(i:Int))%2=i%2 by omega]
  exact ⟨aux _ _ (by rw [d];exact (h.negPos _ l u).1),aux _ _ (h.negPos _ l u).2⟩

theorem Ordered.split (h : Ordered f) (c : Bool) : Regular c f ∨ Extra c f := by
  by_cases u : Extra c f
  · exact .inr u
  obtain ⟨_,_,k⟩ := h.stable u
  exact .inl ⟨_,k.stock⟩

def blank (f : Row) : Row := ⟨f.m,fun _ => false⟩

theorem Ordered.blank (h : Ordered f) : Stock (Readout.blank f) false := by
  have w : Ordered (Readout.blank f) := h
  obtain ⟨t⟩ := w.cuts
  have z : Chosen false (Readout.blank f) := by
    have u : ∃ i, i≤4 ∧ t.slack i=0 := by
      have := t.sum
      have := t.nonneg 0 (by decide);have := t.nonneg 1 (by decide)
      have := t.nonneg 2 (by decide);have := t.nonneg 3 (by decide)
      have := t.nonneg 4 (by decide)
      rcases show t.slack 0=0 ∨ t.slack 1=0 ∨ t.slack 2=0 ∨ t.slack 3=0 ∨ t.slack 4=0 by omega with
        a|a|a|a|a
      · exact ⟨0,by decide,a⟩
      · exact ⟨1,by decide,a⟩
      · exact ⟨2,by decide,a⟩
      · exact ⟨3,by decide,a⟩
      exact ⟨4,by decide,a⟩
    obtain ⟨i,u,v⟩ := u
    exact (t.cell i u).down (by omega)
  have k : Stable t false false := ⟨z,fun _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ => rfl⟩
  rw [show Readout.blank f=shear false (Readout.blank f) by simp [shear,wire,Readout.blank]]
  exact k.stock


#print axioms Ordered.split
end RegisterLimit.Readout
