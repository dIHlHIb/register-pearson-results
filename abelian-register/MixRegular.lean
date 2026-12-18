import MixChoices
namespace RegisterLimit.Readout
open RegisterLimit.Weighted
variable {s t u v : List Row} {f g : Row} {x y a d z : Int} {b c : Bool}
variable {n m k : Nat}


namespace Exact
def UniformSlope (s : List Row) (k : Bool) :=
  ∀ f∈s, ∀ b, Bid [f] 1 b 101 → b=k

variable {k' : Bool}
theorem passive (h : UniformSlope s k') (m : f∈s) (p : Plain f)
    (n : ¬Bid [f] 1 k' 102) : Regular k' f := by
  obtain ⟨C,y,w⟩ := p
  have bare (i : Nat) (u : i≤3) : 2≤C.slack i+C.slack (i+1) := by
    apply Int.le_of_not_gt;intro q
    have x := C.edge i u
    rw [h f m _ (x.down (by omega))] at x
    exact n (x.down (by omega))
  have := C.nonneg 0 (by decide);have := C.nonneg 2 (by decide);have := C.nonneg 4 (by decide)
  have := bare 0 (by decide);have := bare 1 (by decide);have := bare 2 (by decide);have := bare 3 (by decide)
  have := C.sum
  simp only [Nat.reduceAdd] at *
  have z (i) (l : i≤4) : C.tag i=false := by
    apply w i l
    by_cases q : i=2
    · subst i;right;omega
    exact .inl q
  have v : Stable C false k' := by
    refine ⟨y,?_,fun i _ u => z i (by omega),fun i l _ => z i l⟩
    intro i l
    have c : C.slack i+C.slack (i+1)≤2 := by
      rcases show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega with
        rfl|rfl|rfl|rfl <;> simp only [Nat.reduceAdd] <;> omega
    have e := h f m _ ((C.edge i l).down (by omega))
    have same (j) (r : j≤4) : f.bit (C.H j)=f.bit (C.L j) := by
      have u := z j r
      unfold Cuts.tag at u;revert u
      cases f.bit (C.H j) <;> cases f.bit (C.L j) <;> decide
    rw [Bool.false_xor,←e]
    unfold Cuts.back Cuts.fwd
    rw [same i (by omega),same (i+1) (by omega),Bool.xor_comm]
  exact ⟨_,v.stock⟩

theorem active {j : Row} (a : ¬Raised s) (p : ∀ f∈s, Plain f)
    (w : Within [f,g,j] s) (v : Bid [g] 1 k' 102) (u : Bid [j] 1 k' 102) :
    Regular k' f := by
  obtain ⟨C,y,r⟩ := p f (w.sub (by simp))
  obtain ⟨_,z,_⟩ := p g (w.sub (by simp))
  obtain ⟨_,Z,_⟩ := p j (w.sub (by simp))
  have reverse (i) (l : i≤3) : C.back i=xor false k' := by
    rw [Bool.false_xor]
    apply Classical.byContradiction;intro n
    have m : Within [f,g] s := Within.trans (t:=[f,g,j]) ⟨[j],List.Perm.refl _⟩ w
    have e : xor (C.back i) k'≠false := by revert n;cases C.back i <;> cases k' <;> decide
    exact a ⟨_,m,by simp,.inl (show Both [f,g] 0 101 from
      bothBits ((C.revEdge i l).add v) ((y.add z).down (by decide)) e)⟩
  have normal (i) (l : i≤4) : C.tag i=false := by
    by_cases d : i=2
    · subst i
      apply Classical.byContradiction;intro no
      have big : 2≤C.slack 2 := Int.le_of_not_gt (fun e => no (r _ l (.inr (by omega))))
      have L : C.H 1+1=C.L 2 := C.adj 1 (by decide)
      have U : C.H 2+1=C.L 3 := C.adj 2 (by decide)
      have e : xor (f.bit (C.H 1)) (f.bit (C.L 3))=true := by
        have x : xor (f.bit (C.H 1)) (f.bit (C.L 2))=xor false k' := reverse 1 (by decide)
        have g : xor (f.bit (C.H 2)) (f.bit (C.L 3))=xor false k' := reverse 2 (by decide)
        rw [joinBit (joinBit x (flipBit (altBit no))) g];cases k' <;> rfl
      have l := C.hi 1 (by decide);have t := C.lo 3 (by decide)
      have b : Bid [f] (-2) true (-51) := Bid.single l.1 t.1 (by rw [l.2,t.2];decide) e
        (by unfold Cuts.slack at big;omega)
      have W := b.add (v.add u)
      rw [Bool.xor_self,Bool.xor_false] at W
      apply a
      exact ⟨_,w,by simp,.inl (show Both [f,g,j] 0 152 from
        bothBits (W.down (by decide)) ((y.add (z.add Z)).down (by decide)) (by decide))⟩
    exact r i l (.inl d)
  have e : Stable C false k' :=
    ⟨y,reverse,fun i _ l => normal i (by omega),fun i l _ => normal i l⟩
  exact ⟨_,e.stock⟩

theorem sharpen (h : Mixed s) : Upper s ∨ Raised s := by
  by_cases a : Upper s
  · exact .inl a
  right;apply Classical.byContradiction;intro v
  obtain ⟨t,u,rfl,n,l,_,o,q⟩ := h
  have len : (t++u).length=136 := by rw [List.length_append];omega
  have p (f) (m : f∈t++u) := plainRows a v m (o f m)
  obtain ⟨k,r⟩ := firstSlope v len p
  apply q k
  let P (f : Row) := Bid [f] 1 k 102
  have b : Large (t++u) 136 (fun f => P f ∨ (Regular k f)) := by
    refine ⟨_,Within.refl _,len,?_⟩
    intro f m
    by_cases y : P f
    · exact .inl y
    exact .inr (passive r m (p f m) y)
  rcases b.splitTwo (k:=3) (m:=129) (by decide) with x|x
  · have all : Large (t++u) 136 (Regular k) := by
      refine ⟨_,Within.refl _,len,?_⟩
      intro f m
      obtain ⟨c,w,d,g⟩ := x.neighbor (m:=2) (Within.pick m) (by simp)
      match c with
      | [i,j] => exact active v p w (g i (by simp)) (g j (by simp))
      | [] | [_] | _::_::_::_ => simp at d
    exact all.reduce (by decide) (fun _ p => p)
  exact x
end Exact


#print axioms Exact.sharpen
end RegisterLimit.Readout
