import ShapePhase
namespace RegisterLimit.Readout
open RegisterLimit.Weighted
variable {s t u v : List Row} {f g : Row} {x y a d z : Int} {b c : Bool}
variable {n m k : Nat}


variable {C : Cuts f}

theorem chainBit {a b c d : Bool} (p : xor a b=xor c d) : xor a c=xor b d := by
  revert p;cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem joinBit {a b c d e : Bool} (p : xor a b=d) (q : xor b c=e) : xor a c=xor d e := by
  subst d;subst e;cases a <;> cases b <;> cases c <;> rfl

theorem flipBit {a b c : Bool} (p : xor a b=c) : xor b a=c := by rw [Bool.xor_comm,p]

theorem Stable.between (h : Stable C b c) (i j : Nat) (p : i<j) (q : j≤4) :
    xor (f.bit (C.H i)) (f.bit (C.L j))=xor b (wire c ((j:Int)-i)) := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases r : i=j
    · subst j
      rw [show (((i+1:Nat):Int)-i)=1 by omega]
      exact h.reverse i (by omega)
    have u := joinBit (ih (by omega) (by omega)) (flipBit (h.middle j (by omega) (by omega)))
    have a := joinBit u (h.reverse j (by omega))
    rw [a,show ((j+1:Nat):Int)-i=(j:Int)-i+1 by omega,wireAdd,show wire c 1=c by rfl]
    cases b <;> cases c <;> cases wire _ ((j:Int)-i) <;> rfl

theorem Stable.edgeAny (h : Stable C b c) (i j : Nat) (p : i<j) (q : j≤4)
    (l : C.tag i=b) (u : C.tag j=b) :
    xor (f.bit (C.H j)) (f.bit (C.L i))=xor b (wire c ((j:Int)-i)) := by
  have a := joinBit u (flipBit (h.between i j p q))
  rw [joinBit a l]
  cases b <;> cases wire c ((j:Int)-i) <;> rfl

theorem Stable.double (h : Stable C b c) :
    Bid [f] 1 (xor b c) 102 ∨ Bid [f] 2 b 153 := by
  by_cases p : ∃ i, i≤3 ∧ C.slack i+C.slack (i+1)≤1
  · obtain ⟨i,l,q⟩ := p
    exact .inl ((h.forward i l (by omega)).down (by omega))
  have a (i : Nat) (l : i≤3) : 2≤C.slack i+C.slack (i+1) :=
    Int.le_of_not_gt (fun k => p ⟨i,l,by omega⟩)
  have := C.nonneg 0 (by decide);have := C.nonneg 2 (by decide);have := C.nonneg 4 (by decide)
  have := a 0 (by decide);have := a 1 (by decide);have := a 2 (by decide);have := a 3 (by decide)
  have := C.sum
  simp only [Nat.reduceAdd] at *
  have x := C.hi 2 (by decide);have y := C.lo 0 (by decide)
  have t := h.edgeAny 0 2 (by decide) (by decide) (h.normal _ (by decide) (by omega))
    (h.middle _ (by decide) (by decide))
  rw [show wire c (((2:Nat):Int)-((0:Nat):Int))=false by rfl,Bool.xor_false] at t
  have k : C.slack 0+C.slack 1+C.slack 2≤2 := by omega
  have u : C.H 0+1=C.L 1 := C.adj 0 (by decide)
  have v : C.H 1+1=C.L 2 := C.adj 1 (by decide)
  exact .inr (Bid.single x.1 y.1 (by rw [x.2,y.2];omega) t (by unfold Cuts.slack at k;omega))

theorem Cuts.diff (C : Cuts f) (i : Nat) (h : i≤4) :
    52*(i:Int)-4≤C.L i ∧ C.L i≤52*(i:Int) := by
  have := C.len 0 (by decide);have := C.len 1 (by decide)
  have := C.len 2 (by decide);have := C.len 3 (by decide);have := C.len 4 (by decide)
  have := C.first;have := C.last
  have := C.adj 0 (by decide);have := C.adj 1 (by decide)
  have := C.adj 2 (by decide);have := C.adj 3 (by decide)
  simp only [Nat.reduceAdd] at *
  rcases show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega with
    rfl|rfl|rfl|rfl|rfl <;> omega

theorem Stable.negPos (h : Stable C b c) (i : Nat) (l : 1≤i) (u : i≤4) :
    Bid [f] (-(i:Int)) (xor b (wire c i)) (51-52*i) ∧
    Bid [f] (i:Int) (xor b (wire c i)) 0 := by
  have e := h.between 0 i l u
  simp only [Int.natCast_zero,Int.sub_zero] at e
  have a := C.hi 0 (by decide)
  have g := C.lo i u
  have w := C.first
  have := C.len 0 (by decide)
  have := C.diff i u
  have m : (C.L i:Int)≤(C.H 0:Int)+52*i-51 := by
    clear e g this
    induction i with
    | zero => omega
    | succ i ih =>
      have o := C.adj i (by omega)
      by_cases z : i=0
      · subst i;omega
      have := C.len i (by omega)
      have prev := ih (by omega) (by omega)
      omega
  have v : C.H 0+1=C.L 1 := C.adj 0 (by decide)
  by_cases k : i=1
  · subst i;exact ⟨Bid.single a.1 g.1 (by rw [a.2,g.2];omega) e (by omega),
      Bid.single g.1 a.1 (by rw [a.2,g.2];omega) (flipBit e) (by omega)⟩
  exact ⟨Bid.single a.1 g.1 (by rw [a.2,g.2];omega) e (by omega),
    Bid.single g.1 a.1 (by rw [a.2,g.2];omega) (flipBit e) (by omega)⟩


#print axioms Stable.negPos
end RegisterLimit.Readout
