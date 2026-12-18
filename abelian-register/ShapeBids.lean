import ShapeCuts
namespace RegisterLimit.Readout
open RegisterLimit.Weighted
variable {s t u v : List Row} {f g : Row} {x y a d z : Int} {b c : Bool}
variable {n m k : Nat}


variable {v₁ v₂ : Int} {i j : Nat}

def Bid (s : List Row) (d : Int) (b : Bool) (v : Int) :=
  ∃ x y z w l r, Run s x z l ∧ Run s y w r ∧
    (z-w)%1024=d%1024 ∧ xor l r=b ∧ v≤x-y

theorem Bid.down (h : Bid s d b x) (l : y≤x) : Bid s d b y := by
  obtain ⟨_,_,_,_,_,_,q,r,e,p,a⟩ := h
  exact ⟨_,_,_,_,_,_,q,r,e,p,by omega⟩

theorem Bid.rev (h : Bid s d b x) : Bid s (-d) b (-255*(s.length:Int)) := by
  obtain ⟨_,_,_,_,_,_,q,r,e,p,_⟩ := h
  have := inputRange q;have := inputRange r
  exact ⟨_,_,_,_,_,_,r,q,by omega,by rw [Bool.xor_comm];exact p,by omega⟩

theorem Bid.add (h : Bid s d b x) (k : Bid t a c y) : Bid (s++t) (d+a) (xor b c) (x+y) := by
  obtain ⟨_,_,_,_,_,_,q,r,e,rfl,z⟩ := h
  obtain ⟨_,_,_,_,_,_,Q,R,E,rfl,Z⟩ := k
  exact ⟨_,_,_,_,_,_,join q Q,join r R,by omega,xorSwap ..,by omega⟩

theorem Bid.perm (h : Bid s d b x) (p : s.Perm t) : Bid t d b x := by
  obtain ⟨_,_,_,_,_,_,q,r,e,v,z⟩ := h
  exact ⟨_,_,_,_,_,_,permInc p _ _ _ q,permInc p _ _ _ r,e,v,z⟩

theorem Bid.shear (h : Bid s d b x) (c : Bool) :
    Bid (s.map (Readout.shear c)) d (xor b (wire c d)) x := by
  obtain ⟨_,_,z,w,_,_,q,r,e,rfl,v⟩ := h
  exact ⟨_,_,_,_,_,_,runShear c q,runShear c r,e,
    by rw [xorSwap,←wireAdd,show wire c (z+w)=wire c d by unfold wire;rw [show (z+w)%2=d%2 by omega]],v⟩

theorem Bid.nil : Bid [] 0 false 0 :=
  ⟨_,_,_,_,_,_,.nil,.nil,rfl,rfl,by decide⟩

theorem Bid.single (I : i≤255) (J : j≤255) (v : coord f i-coord f j=d)
    (e : xor (f.bit i) (f.bit j)=b) (r : x≤(i:Int)-j) : Bid [f] d b x := by
  exact ⟨_,_,_,_,_,_,.cons i I .nil,.cons j J .nil,by unfold coord center10 at v;omega,
    by simpa using e,by simpa using r⟩

def Chosen (b : Bool) (f : Row) := Bid [f] 0 b 51
def Forward (k : Bool) (f : Row) := ∃ b, Chosen b f ∧ Bid [f] 1 (xor b k) 101

def Extra (k : Bool) (f : Row) := ∃ b, Chosen b f ∧
  (Bid [f] 0 (!b) 49 ∨ Bid [f] (-1) (!(xor b k)) (-1) ∨ Bid [f] (-2) (!b) (-50))

namespace Cuts
variable (C : Cuts f)
def fwd (i : Nat) := xor (f.bit (C.H (i+1))) (f.bit (C.L i))
def back (i : Nat) := xor (f.bit (C.H i)) (f.bit (C.L (i+1)))

theorem cell (i) (l : i≤4) : Bid [f] 0 (C.tag i) (51-C.slack i) :=
  Bid.single (C.hi i l).1 (C.lo i l).1 (by rw [(C.hi i l).2,(C.lo i l).2];omega)
    rfl (by unfold slack;omega)

theorem edge (i) (l : i≤3) : Bid [f] 1 (C.fwd i) (103-C.slack i-C.slack (i+1)) := by
  have a := C.hi (i+1) (by omega)
  have b := C.lo i (by omega)
  have := C.adj i l
  exact Bid.single a.1 b.1 (by rw [a.2,b.2];omega) rfl (by unfold slack;omega)

theorem revEdge (i) (l : i≤3) : Bid [f] (-1) (C.back i) (-1) := by
  have a := C.lo (i+1) (by omega)
  have b := C.hi i (by omega)
  have := C.adj i l
  exact Bid.single b.1 a.1 (by rw [a.2,b.2];omega) rfl (by omega)

theorem someCell (C : Cuts f) : ∃ b, Chosen b f := by
  have z : ∃ i, i≤4 ∧ C.slack i=0 := by
    apply Classical.byContradiction
    intro no
    have pos (i) (l : i≤4) : 1≤C.slack i := by
      have := C.nonneg i l;have : C.slack i≠0 := fun k => no ⟨i,l,k⟩;omega
    have := pos 0 (by decide);have := pos 1 (by decide);have := pos 2 (by decide)
    have := pos 3 (by decide);have := pos 4 (by decide);have := C.sum;omega
  obtain ⟨i,l,p⟩ := z
  exact ⟨_,(C.cell i l).down (by omega)⟩

theorem cheap (C : Cuts f) : ∃ i, i≤3 ∧ C.slack i+C.slack (i+1)≤2 := by
  have := C.sum;have := C.nonneg 2 (by decide)
  by_cases a : C.slack 0+C.slack 1≤2
  · exact ⟨0,by decide,a⟩
  exact ⟨3,by decide,show C.slack 3+C.slack 4≤2 by omega⟩
end Cuts

theorem Ordered.forward (h : Ordered f) : Forward false f ∨ Forward true f := by
  obtain ⟨C⟩ := h.cuts
  obtain ⟨b,p⟩ := C.someCell
  obtain ⟨i,l,a⟩ := C.cheap
  have e := (C.edge i l).down (y:=101) (by omega)
  by_cases m : C.fwd i=b
  · exact .inl ⟨b,p,by simpa [m] using e⟩
  exact .inr ⟨b,p,by rw [show xor b true=C.fwd i by revert m;cases b <;> cases C.fwd i <;> decide];exact e⟩


#print axioms Ordered.forward
end RegisterLimit.Readout
