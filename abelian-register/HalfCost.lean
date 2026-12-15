import HalfOdd
namespace RegisterLimit.Readout
variable {s t : List Row} {f : Row} {x y z w K U : Int} {b c : Bool}
variable {V : Bool → Int} {D : Nat}

variable {v d e u M : Int}
variable {g : Row} {i j a k : Nat}

theorem samePrice (p : LocalWidth f M) (l : M≤3) :
    ∃ i j : Nat, i≤255 ∧ j≤255 ∧ f.bit i=f.bit j ∧ 51-M≤net ((i:Int)-j) (f.m i-f.m j) := by
  have alt (i) : f.bit 255=f.bit 0 ∨ f.bit i=f.bit 0 ∨ f.bit 255=f.bit i := by
    cases f.bit 255 <;> cases f.bit i <;> cases f.bit 0 <;> decide
  have edge (i j) (a : i≤255) (b : j≤255) (e : f.bit i=f.bit j)
      (big : 52+50*M≤(i:Int)-j) : 51-M≤net ((i:Int)-j) (f.m i-f.m j) := by
    have := p _ _ a b e;unfold net;omega
  by_cases low : M≤1
  · rcases alt 127 with v|v|v
    · exact ⟨255,0,by decide,by decide,v,edge _ _ (by decide) (by decide) v (by omega)⟩
    · exact ⟨127,0,by decide,by decide,v,edge _ _ (by decide) (by decide) v (by omega)⟩
    exact ⟨255,127,by decide,by decide,v,edge _ _ (by decide) (by decide) v (by omega)⟩
  by_cases flip : ∃ i, i≤50 ∧ f.bit i≠f.bit 0
  · obtain ⟨i,a,b⟩ := flip
    rcases alt i with v|v|v
    · exact ⟨255,0,by decide,by decide,v,edge _ _ (by decide) (by decide) v (by omega)⟩
    · contradiction
    exact ⟨255,i,by decide,by omega,v,edge _ _ (by decide) (by omega) v (by omega)⟩
  have constant (i) (a : i≤50) : f.bit i=f.bit 0 :=
    Classical.byContradiction (fun v => flip ⟨i,a,v⟩)
  obtain ⟨i,j,_,u,_,v,r⟩ := spread f 0
  have e := (constant i (by omega)).trans (constant j (by omega)).symm
  exact ⟨i,j,by omega,by omega,e,by unfold net;omega⟩

def priceAt (f : Row) (M : Int) (b c : Bool) :=
  ∃ i j : Nat, i≤255 ∧ j≤255 ∧ xor (f.bit i) b=xor (f.bit j) c ∧
    (if M≤3 then 51-M else 0)≤net ((i:Int)-j) (f.m i-f.m j)

theorem offer (p : LocalWidth f M) (a : Active f ∨ b=c) : priceAt f M b c := by
  by_cases eq : b=c
  · subst c
    by_cases l : M≤3
    · obtain ⟨i,j,u,v,e,r⟩ := samePrice p l
      exact ⟨i,j,u,v,by rw [e],by rw [if_pos l];exact r⟩
    exact ⟨0,0,by decide,by decide,rfl,by simp [l,net]⟩
  have act := a.resolve_right eq
  have tag (i j) (h : f.bit i≠f.bit j) : xor (f.bit i) b=xor (f.bit j) c := by
    clear a;revert h eq
    cases f.bit i <;> cases f.bit j <;> cases b <;> cases c <;> decide
  by_cases l : M≤3
  · apply Classical.byContradiction
    intro no
    apply noWeak p act _ l
    intro i j hi hj h
    have lim : net ((i:Int)-j) (f.m i-f.m j)<51-M :=
      Int.lt_of_not_ge (fun e => no ⟨i,j,hi,hj,tag i j h,by rw [if_pos l];exact e⟩)
    unfold net at lim;omega
  obtain ⟨i,u,h⟩ := act
  by_cases v : 0≤net ((i:Int)-0) (f.m i-f.m 0)
  · exact ⟨i,0,u,by decide,tag i 0 h,by rw [if_neg l];exact v⟩
  exact ⟨0,i,by decide,u,tag 0 i (Ne.symm h),by rw [if_neg l];unfold net at *;omega⟩

theorem defeat (p : Bound (f::s)) (n : s.length=127)
    (m : Cap s M) (r : LocalWidth f (511-M)) (a : Active f ∨ ∀ g∈s, ¬Active g) : False := by
  obtain ⟨x,y,z,w,b,c,l,t,u,v⟩ := charges m
  rw [n] at u v
  obtain ⟨i,j,hi,hj,e,q⟩ := offer r (a.imp_right (fun k => l.fixed t k))
  have top := Run.cons (f:=f) i hi l
  rw [e] at top
  have lim := (p _ _ _ _ _ top (.cons j hj t)).2
  rw [show (i:Int)+x-(j+y)=(i:Int)-j+(x-y) by omega,
      show f.m i+z-(f.m j+w)=f.m i-f.m j+(z-w) by omega] at lim
  have := netAdd ((i:Int)-j) (f.m i-f.m j) (x-y) (z-w)
  split at q <;> omega
#print axioms offer
#print axioms defeat
end RegisterLimit.Readout
