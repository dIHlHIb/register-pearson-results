import SharpSwitch
namespace RegisterLimit.Readout
open RegisterLimit.Weighted
variable {s t u v : List Row} {f g : Row} {x y a d z : Int} {b c : Bool}
variable {n m k : Nat}

namespace Exact
variable {M K : Int} {mode : Nat}
theorem samePrice (kind : mode=1 ∨ mode=2) (p : LocalWidth f M) (l : M≤3) :
    ∃ i j : Nat, i≤255 ∧ j≤255 ∧ f.bit i=f.bit j ∧ 52-M≤pay mode ((i:Int)-j) (f.m i-f.m j) := by
  have alt (i) : f.bit 255=f.bit 0 ∨ f.bit i=f.bit 0 ∨ f.bit 255=f.bit i := by
    cases f.bit 255 <;> cases f.bit i <;> cases f.bit 0 <;> decide
  have edge (i j) (a : i≤255) (b : j≤255) (e : f.bit i=f.bit j)
      (big : 52+51*M≤(i:Int)-j) : 52-M≤pay mode ((i:Int)-j) (f.m i-f.m j) := by
    have := p 0 0 (by decide) (by decide) rfl;have := p _ _ a b e;rcases kind with rfl|rfl <;> simp [pay,penalty] <;> omega
  by_cases low : M≤1
  · rcases alt 127 with v|v|v
    · exact ⟨255,0,by decide,by decide,v,edge _ _ (by decide) (by decide) v (by omega)⟩
    · exact ⟨127,0,by decide,by decide,v,edge _ _ (by decide) (by decide) v (by omega)⟩
    exact ⟨255,127,by decide,by decide,v,edge _ _ (by decide) (by decide) v (by omega)⟩
  by_cases flip : ∃ i, i≤(if M=2 then 101 else 50) ∧ f.bit i≠f.bit 0
  · obtain ⟨i,a,b⟩ := flip
    have aa : (M=2 ∧ i≤101) ∨ (M=3 ∧ i≤50) := by split at a <;> omega
    rcases alt i with v|v|v
    · exact ⟨255,0,by decide,by decide,v,edge _ _ (by decide) (by decide) v (by omega)⟩
    · contradiction
    exact ⟨255,i,by decide,by omega,v,edge _ _ (by decide) (by omega) v (by omega)⟩
  have constant (i) (a : i≤(if M=2 then 101 else 50)) : f.bit i=f.bit 0 :=
    Classical.byContradiction (fun v => flip ⟨i,a,v⟩)
  by_cases z : M=2
  · subst M
    have w (i) (l : i≤101) : f.bit i=f.bit 0 := constant i l
    by_cases u : ∃ i, i≤51 ∧ f.m (i+50)≤f.m i
    · obtain ⟨i,l,v⟩ := u
      exact ⟨i+50,i,by omega,by omega,(w _ (by omega)).trans (w _ (by omega)).symm,
        by rcases kind with rfl|rfl <;> simp [pay,penalty] <;> omega⟩
    have h (i : Nat) (l : i≤51) : f.m i<f.m (i+50) :=
      Int.lt_of_not_ge (fun g => u ⟨_,l,g⟩)
    obtain ⟨j,q,o⟩ := RegisterLower.least (fun j => f.m 0<f.m j) 50 (h 0 (by decide))
    have := o 50 (h 0 (by decide))
    cases j with
    | zero => omega
    | succ j =>
      have a : f.m j≤f.m 0 := Int.le_of_not_gt (fun b => by have := o j b;omega)
      have g := h (j+1) (by omega)
      rw [Nat.add_assoc,show (1:Nat)+50=51 by decide] at g
      exact ⟨j,j+51,by omega,by omega,(w _ (by omega)).trans (w _ (by omega)).symm,
        by rcases kind with rfl|rfl <;> simp [pay,penalty] <;> omega⟩
  have : M=3 := by omega
  simp only [if_neg z] at constant
  obtain ⟨i,j,_,u,_,v,r⟩ := spread f 0
  have e := (constant i (by omega)).trans (constant j (by omega)).symm
  exact ⟨i,j,by omega,by omega,e,by rcases kind with rfl|rfl <;> simp [pay,penalty] <;> omega⟩

def priceAt (mode : Nat) (f : Row) (M : Int) (b c : Bool) :=
  ∃ i j : Nat, i≤255 ∧ j≤255 ∧ xor (f.bit i) b=xor (f.bit j) c ∧
    (if M≤3 then 52-M else 1)≤pay mode ((i:Int)-j) (f.m i-f.m j)

theorem offer (kind : mode=1 ∨ mode=2) (p : LocalWidth f M) (a : Active f ∨ b=c) : priceAt mode f M b c := by
  by_cases eq : b=c
  · subst c
    by_cases l : M≤3
    · obtain ⟨i,j,u,v,e,r⟩ := samePrice kind p l
      exact ⟨i,j,u,v,by rw [e],by rw [if_pos l];exact r⟩
    have q : ∃ i j : Nat, i<j ∧ j≤2 ∧ f.bit i=f.bit j := by
      by_cases a : f.bit 0=f.bit 1
      · exact ⟨0,1,by decide,by decide,a⟩
      by_cases b : f.bit 0=f.bit 2
      · exact ⟨0,2,by decide,by decide,b⟩
      exact ⟨1,2,by decide,by decide,by revert a b;cases f.bit 0 <;> cases f.bit 1 <;> cases f.bit 2 <;> decide⟩
    obtain ⟨i,j,r,u,v⟩ := q
    by_cases w : f.m j≤f.m i
    · exact ⟨j,i,by omega,by omega,by rw [v],by rw [if_neg l];rcases kind with rfl|rfl <;> simp [pay,penalty] <;> omega⟩
    exact ⟨i,j,by omega,by omega,by rw [v],by rw [if_neg l];rcases kind with rfl|rfl <;> simp [pay,penalty] <;> omega⟩
  have act := a.resolve_right eq
  have tag (i j) (h : f.bit i≠f.bit j) : xor (f.bit i) b=xor (f.bit j) c := by
    clear a;revert h eq
    cases f.bit i <;> cases f.bit j <;> cases b <;> cases c <;> decide
  by_cases l : M≤3
  · apply Classical.byContradiction
    intro no
    apply noQuiet (mode:=mode) _ p act l
    refine ⟨kind,?_⟩
    intro i j hi hj h
    have lim : pay mode ((i:Int)-j) (f.m i-f.m j)<52-M :=
      Int.lt_of_not_ge (fun e => no ⟨i,j,hi,hj,tag i j h,by rw [if_pos l];exact e⟩)
    omega

  obtain ⟨i,u,h⟩ := act
  obtain ⟨j,t,r⟩ := RegisterLower.least (fun k => f.bit k≠f.bit 0) i h
  have q := r i h
  cases j with
  | zero => contradiction
  | succ j =>
    have v : f.bit j=f.bit 0 := Classical.byContradiction (fun n => by have := r j n;omega)
    have g : f.bit (j+1)≠f.bit j := by rw [v];exact t
    by_cases k : f.m (j+1)≤f.m j
    · exact ⟨j+1,j,by omega,by omega,tag _ _ g,by rw [if_neg l];rcases kind with rfl|rfl <;> simp [pay,penalty] <;> omega⟩
    exact ⟨j,j+1,by omega,by omega,tag _ _ (Ne.symm g),by rw [if_neg l];rcases kind with rfl|rfl <;> simp [pay,penalty] <;> omega⟩

theorem defeat (kind : mode=1 ∨ mode=2) (p : Priced (f::s) mode) (n : s.length=127)
    (m : Cap s M) (r : LocalWidth f (511-M)) (a : Active f ∨ ∀ g∈s, ¬Active g) : False := by
  obtain ⟨x,y,z,w,b,c,l,t,u,v,d⟩ := bill mode m
  rw [n] at u v d
  obtain ⟨i,j,hi,hj,e,q⟩ := offer kind r (a.imp_right (fun k => l.fixed t k))
  have top := Run.cons (f:=f) i hi l
  rw [e] at top
  have lim := (p _ _ _ _ _ top (.cons j hj t)).2
  rw [show (i:Int)+x-(j+y)=(i:Int)-j+(x-y) by omega,
      show f.m i+z-(f.m j+w)=f.m i-f.m j+(z-w) by omega] at lim
  have cut := r 0 0 (by decide) (by decide) rfl
  rcases lim with lim|lim
  · have := payAdd mode ((i:Int)-j) (f.m i-f.m j) (x-y) (z-w)
    split at q <;> omega
  have nn : 0≤pay mode ((i:Int)-j) (f.m i-f.m j) := by split at q <;> omega
  rcases kind with rfl|rfl <;> simp [pay,penalty] at nn <;> omega
end Exact


#print axioms Exact.defeat
end RegisterLimit.Readout
