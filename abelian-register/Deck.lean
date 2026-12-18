import Gap
namespace RegisterLimit.Readout.Cut
open RegisterLimit.Weighted RegisterLimit.Binary
variable {f : Row}

def Good (f : Row) := Sized f ∧ Few f 5

theorem Good.core (h : Good f) : ∃ L H : Nat → Nat,
    (∀ i, i≤4 → L i≤255 ∧ H i≤255 ∧ f.m (L i)=(i:Int) ∧ f.m (H i)=(i:Int) ∧
      f.bit (H i)=f.bit (L i)) ∧
    L 0=0 ∧ H 4=255 ∧ (∀ i, i≤3 → H i+1=L (i+1)) ∧
    (∀ i, i≤4 → L i+47≤H i ∧ H i≤L i+51) := by
  obtain ⟨⟨g,hg,e⟩,l,hb,hl⟩ := h
  obtain ⟨C⟩ := hg.cuts
  have hm (i : Nat) : f.m i=coord g i := by subst e;rfl
  have lo (i : Nat) (u : i≤4) : C.L i≤255 ∧ f.m (C.L i)=(i:Int) :=
    ⟨(C.lo i u).1,(hm _).trans (C.lo i u).2⟩
  have hi (i : Nat) (u : i≤4) : C.H i≤255 ∧ f.m (C.H i)=(i:Int) :=
    ⟨(C.hi i u).1,(hm _).trans (C.hi i u).2⟩
  have same (i : Nat) (u : i≤4) : f.bit (C.H i)=f.bit (C.L i) := by
    have P (i j : Nat) (a : i<5) (b : j<5) (q : l (C.L i)=l (C.L j)) : i=j := by
      have := (hl _ _ (lo i (by omega)).1 (lo j (by omega)).1 q).1
      have := (lo i (by omega)).2
      have := (lo j (by omega)).2
      omega
    obtain ⟨j,hj,e'⟩ := saturated hb C.L (fun i a => (lo i (by omega)).1) P (hi i u).1
    obtain ⟨q,r⟩ := hl _ _ (hi i u).1 (lo j (by omega)).1 e'
    have := (hi i u).2
    have := (lo j (by omega)).2
    have jj : j=i := by omega
    rw [jj] at r
    exact r
  exact ⟨C.L,C.H,fun i u => ⟨(lo i u).1,(hi i u).1,(lo i u).2,(hi i u).2,same i u⟩,
    C.first,C.last,C.adj,C.len⟩

theorem Good.cards (h : Good f) :
    (Offer [f] 0 false 51 ∧ Offer [f] 4 (xor (f.bit 255) (f.bit 0)) 255) ∧
    (∃ b, Offer [f] 1 b 101 ∧ Offer [f] (-1) b (-1)) ∧
    ((∃ b, Offer [f] 1 b 102 ∧ Offer [f] (-1) b (-1)) ∨
      (∃ b, Offer [f] 2 b 153 ∧ Offer [f] (-2) b (-51))) := by
  obtain ⟨L,H,k,hz,e4,adj,len⟩ := Good.core h
  obtain ⟨hs,_⟩ := h
  obtain ⟨m0,m255⟩ := hs.ends
  have xs (b : Bool) : xor b b=false := by cases b <;> rfl
  have xc (b c : Bool) : xor b c=xor c b := by cases b <;> cases c <;> rfl
  have l0 := len 0 (by omega)
  have l1 := len 1 (by omega)
  have l2 := len 2 (by omega)
  have l3 := len 3 (by omega)
  have l4 := len 4 (by omega)
  have j0 : H 0+1=L 1 := adj 0 (by omega)
  have j1 : H 1+1=L 2 := adj 1 (by omega)
  have j2 : H 2+1=L 3 := adj 2 (by omega)
  have j3 : H 3+1=L 4 := adj 3 (by omega)
  have step (i : Nat) (u : i≤3) (x : Int) (w : x≤(H (i+1):Int)-L i) :
      ∃ b, Offer [f] 1 b x ∧ Offer [f] (-1) b (-1) := by
    obtain ⟨a1,a2,a3,a4,a5⟩ := k i (by omega)
    obtain ⟨b1,b2,b3,b4,b5⟩ := k (i+1) (by omega)
    have ad := adj i u
    refine ⟨xor (f.bit (L (i+1))) (f.bit (L i)),?_,?_⟩
    · have o : Offer [f] 1 (xor (f.bit (H (i+1))) (f.bit (L i))) x :=
        tag f b2 a1 (by omega) w
      rw [b5] at o
      exact o
    · have o : Offer [f] (-1) (xor (f.bit (H i)) (f.bit (L (i+1)))) (-1) :=
        tag f a2 b1 (by omega) (by omega)
      rw [a5,xc] at o
      exact o
  have z0 : ∃ i, i≤4 ∧ H i=L i+51 := by
    apply Classical.byContradiction
    intro no
    have n (i : Nat) (u : i≤4) : H i<L i+51 := by
      have := (len i u).2
      have : H i≠L i+51 := fun q => no ⟨i,u,q⟩
      omega
    have := n 0 (by omega)
    have := n 1 (by omega)
    have := n 2 (by omega)
    have := n 3 (by omega)
    have := n 4 (by omega)
    omega
  have e101 : ∃ i, i≤3 ∧ (101:Int)≤(H (i+1):Int)-L i := by
    apply Classical.byContradiction
    intro no
    have n (i : Nat) (u : i≤3) : (H (i+1):Int)-L i<101 := by
      by_cases q : (101:Int)≤(H (i+1):Int)-L i
      · exact (no ⟨i,u,q⟩).elim
      · omega
    have n0 : (H 1:Int)-L 0<101 := n 0 (by omega)
    have n2 : (H 3:Int)-L 2<101 := n 2 (by omega)
    omega
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · obtain ⟨i,u,q⟩ := z0
    obtain ⟨a1,a2,a3,a4,a5⟩ := k i u
    have o : Offer [f] 0 (xor (f.bit (H i)) (f.bit (L i))) 51 :=
      tag f a2 a1 (by omega) (by omega)
    rw [a5,xs] at o
    exact o
  · exact tag f (i:=255) (j:=0) (by omega) (by omega) (by omega) (by omega)
  · obtain ⟨i,u,q⟩ := e101
    exact step i u 101 q
  · by_cases g : ∃ i, i≤3 ∧ (102:Int)≤(H (i+1):Int)-L i
    · obtain ⟨i,u,q⟩ := g
      exact Or.inl (step i u 102 q)
    · have n (i : Nat) (u : i≤3) : (H (i+1):Int)-L i<102 := by
        by_cases q : (102:Int)≤(H (i+1):Int)-L i
        · exact (g ⟨i,u,q⟩).elim
        · omega
      have n0 : (H 1:Int)-L 0<102 := n 0 (by omega)
      have n1 : (H 2:Int)-L 1<102 := n 1 (by omega)
      have n2 : (H 3:Int)-L 2<102 := n 2 (by omega)
      have n3 : (H 4:Int)-L 3<102 := n 3 (by omega)
      have c1 : (153:Int)≤(H 2:Int)-L 0 := by omega
      have c2 : (-51:Int)≤(H 0:Int)-L 2 := by omega
      obtain ⟨a1,a2,a3,a4,a5⟩ := k 0 (by omega)
      obtain ⟨b1,b2,b3,b4,b5⟩ := k 2 (by omega)
      refine Or.inr ⟨xor (f.bit (L 2)) (f.bit (L 0)),?_,?_⟩
      · have o : Offer [f] 2 (xor (f.bit (H 2)) (f.bit (L 0))) 153 :=
          tag f b2 a1 (by omega) c1
        rw [b5] at o
        exact o
      · have o : Offer [f] (-2) (xor (f.bit (H 0)) (f.bit (L 2))) (-51) :=
          tag f a2 b1 (by omega) c2
        rw [a5,xc] at o
        exact o

end RegisterLimit.Readout.Cut
