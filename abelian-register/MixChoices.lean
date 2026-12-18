import SharpPure
namespace RegisterLimit.Readout
open RegisterLimit.Weighted
variable {s t u v : List Row} {f g : Row} {x y a d z : Int} {b c : Bool}
variable {n m k : Nat}


namespace Exact
def Raised (s : List Row) :=
  ∃ u, Within u s ∧ u.length≤3 ∧
    (Both u 0 (51*(u.length:Int)-1) ∨ Both u 1 (51*(u.length:Int)+50))

def Upper (s : List Row) :=
  ∃ f∈s, Both [f] 4 204 ∨ Both [f] 3 152

def Plain (f : Row) :=
  ∃ C : Cuts f, Bid [f] 0 false 51 ∧
    ∀ i, i≤4 → (i≠2 ∨ C.slack i≤1) → C.tag i=false

theorem bothBits (p : Bid s d b x) (q : Bid s d c x) (e : b≠c) : Both s d x := by
  intro k
  rcases show k=b ∨ k=c by revert e;cases b <;> cases c <;> cases k <;> decide with rfl|rfl
  · exact p
  exact q

theorem fixedTrim (n : ¬Upper s) (m : f∈s) (X : Trim f d b) (Y : Trim f d c)
    (v : d=0 ∨ d=1) : b=c := by
  apply Classical.byContradiction;intro neq
  have e : xor (flip f) b≠xor (flip f) c := by
    revert neq;cases flip f <;> cases b <;> cases c <;> decide
  have a := bothBits X Y e
  rcases v with rfl|rfl
  · exact n ⟨f,m,.inl a⟩
  exact n ⟨f,m,.inr a⟩

theorem CutsOuter {C : Cuts f} (n : ¬Upper s) (m : f∈s) (o : Ordered f) {i : Nat}
    (l : i≤4) (u : i≠2) : C.tag i=false := by
  have a := C.hi i l;have b := C.lo i l
  have same {a b c : Bool} (h : xor a c=xor b c) : xor a b=false := by
    revert h;cases a <;> cases b <;> cases c <;> decide
  by_cases r : i≤1
  · have p := o.trimLow a.1 (by omega)
    have q := o.trimLow b.1 (by omega)
    rw [a.2] at p;rw [b.2] at q
    exact same (fixedTrim n m p q (by omega))
  have p := o.trimHigh a.1 (by omega)
  have q := o.trimHigh b.1 (by omega)
  rw [a.2] at p;rw [b.2] at q
  exact same (fixedTrim n m p q (by omega))

theorem plainRows (n : ¬Upper s) (v : ¬Raised s) (m : f∈s) (o : Ordered f) : Plain f := by
  obtain ⟨C⟩ := o.cuts
  have small : ∃ j, j≤4 ∧ j≠2 ∧ C.slack j≤1 := by
    apply Classical.byContradiction;intro no
    have x (j) (l : j≤4) (u : j≠2) : 2≤C.slack j :=
      Int.le_of_not_gt (fun w => no ⟨j,l,u,by omega⟩)
    have := x 0 (by decide) (by decide);have := x 1 (by decide) (by decide)
    have := x 3 (by decide) (by decide);have := x 4 (by decide) (by decide)
    have := C.sum;have := C.nonneg 2 (by decide);omega
  obtain ⟨j,l,r,u⟩ := small
  have even := C.cell j l
  rw [CutsOuter n m o l r] at even
  have fixed {b : Bool} (p : Bid [f] 0 b 50) : b=false := by
    apply Classical.byContradiction;intro ne
    exact v ⟨_,Within.pick m,by simp,.inl (show Both [f] 0 50 from bothBits p (even.down (by omega)) ne)⟩
  obtain ⟨b,p⟩ := C.someCell
  unfold Chosen at p
  have e := fixed (p.down (by decide))
  subst b
  refine ⟨C,p,?_⟩
  intro i y a
  rcases a with a|a
  · exact CutsOuter n m o y a
  exact fixed ((C.cell i y).down (by omega))

theorem oneBit (p : Plain f) : ∃ b, Bid [f] 1 b 101 := by
  obtain ⟨C,_⟩ := p
  obtain ⟨i,l,u⟩ := C.cheap
  exact ⟨_,(C.edge i l).down (by omega)⟩

theorem firstSlope (a : ¬Raised s) (l : s.length=136) (p : ∀ f∈s, Plain f) :
    ∃ k, ∀ f∈s, ∀ b, Bid [f] 1 b 101 → b=k := by
  have t : Large s 136 (fun f => Bid [f] 1 false 101 ∨ Bid [f] 1 true 101) := by
    refine ⟨s,Within.refl _,l,?_⟩
    intro f m;obtain ⟨b,r⟩ := oneBit (p f m)
    cases b
    · exact .inl r
    exact .inr r
  have u : ∃ b, Large s 2 (fun f => Bid [f] 1 b 101) := by
    rcases t.splitTwo (k:=2) (m:=2) (by decide) with v|v
    · exact ⟨false,v⟩
    exact ⟨true,v⟩
  obtain ⟨k,w⟩ := u
  refine ⟨k,?_⟩
  intro f m b h
  obtain ⟨u,z,d,g⟩ := w.neighbor (m:=1) (Within.pick m) (by simp)
  match u with
  | [j] =>
    have c : Within [f,j] s := z
    obtain ⟨_,x,_⟩ := p f m
    obtain ⟨_,y,_⟩ := p j (c.sub (by simp))
    have U := h.add y
    have V := x.add (g j (by simp))
    rw [Bool.xor_false] at U;rw [Bool.false_xor] at V
    exact Classical.byContradiction (fun e => a ⟨_,c,by simp,.inr (bothBits U V e)⟩)
  | [] | _::_::_ => simp at d
end Exact


#print axioms Exact.firstSlope
end RegisterLimit.Readout
