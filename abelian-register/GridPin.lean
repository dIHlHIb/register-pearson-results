import GridExact
namespace Slope.Grid
open UniqueSum UniqueSum.Group Reserve
open RegisterLower (rightZero cancel)
variable {G : Type} [Group G] {d : G} {a : Row G} {l b g r : List (Row G)} {D t M K : Nat}


theorem strongRefund (inj : Long d) (bd : ∀ a∈l, Bounded d a) (high : ∀ a∈l, High d a)
    (j : Nat) (room : j≤l.length) :
    ∃ u v, Path l (mul (-d) j) u v ∧ 52*l.length+v≤u+3*total (width d) l+29*j ∧ v≤u+j := by
  induction l generalizing j with
  | nil =>
    simp at room
    subst j
    exact ⟨0,0,.nil,by simp [total]⟩
  | cons a l ih =>
    have A := bd a (by simp)
    have B := high a (by simp)
    have := highSize A B
    have := A.1
    have := localPrice a
    have rest := ih (fun b h => bd b (by simp [h])) (fun b h => high b (by simp [h]))
    rw [List.length_cons] at room ⊢
    rw [show total (width d) (a::l)=width d a+total (width d) l by rfl]
    cases j with
    | zero =>
      obtain ⟨u,v,p,c⟩ := rest 0 (by omega)
      have := a.fit
      have := a.len
      have st : Step a 0 a.hi a.lo := ⟨a.fit,by omega,by rw [zero_add,a.eq]⟩
      have t := Path.cons st p
      rw [zero_add] at t
      exact ⟨_,_,t,by omega⟩
    | succ j =>
      obtain ⟨u,v,p,c⟩ := rest j (by omega)
      obtain ⟨x,y,st,cost⟩ := reverse inj A B (k:=1) (by omega) (by omega)
      have t := Path.cons st p
      rw [←mul_add,Nat.add_comm 1 j] at t
      exact ⟨_,_,t,by omega⟩


theorem pinnedSizes (inj : Long d) (bd : ∀ a∈(l++g)++b, Bounded d a)
    (low : ∀ a∈l, Low d a) (high : ∀ a∈g, High d a)
    (rest : ∀ a∈b, ¬Low d a ∧ ¬High d a) (order : l.length≤g.length)
    (valid : Valid ((l++g)++b) D) (top : 2*D<31*((l++g)++b).length)
    (slope : 2*D+24*total (width d) ((l++g)++b)≤220*((l++g)++b).length) :
    b=[] ∧ total (width d) l=7*l.length ∧ total (width d) g=8*g.length ∧
    7*l.length<g.length ∧ 2*D=52*l.length+28*g.length := by
  have bound (a) (ha : a∈l++g) := bd a (List.mem_append_left _ ha)
  have bg (a) (m : a∈g) := bound a (List.mem_append_right _ m)
  obtain ⟨j,le,small,p⟩ := supply (fun a h => bound a (List.mem_append_left _ h)) low
  have big := measure d g 8 (fun a h => highSize (bg a h) (high a h))
  obtain ⟨x,y,t,hp⟩ := baseline b
  have extra := measure d b 8 (by
    intro a h
    have n := (rest a h).1
    unfold Low at n
    omega)
  have fee : 55*b.length≤total RowN.r b+3*total (width d) b := by
    suffices ∀ r : List (Row G), (∀ a∈r, a∈b) → 55*r.length≤total RowN.r r+3*total (width d) r from
      this b (by simp)
    intro r
    induction r with
    | nil => simp [total]
    | cons a r ih =>
      intro sub
      have m := sub a (by simp)
      have := (residue (bd a (List.mem_append_right _ m)) (rest a m).2 (fun h => (rest a m).1 h.1)).1
      have := ih (fun c h => sub c (by simp [h]))
      change 55*(r.length+1)≤a.r+total RowN.r r+3*(width d a+total (width d) r)
      omega

  simp only [List.length_append,addTotal] at top slope
  by_cases room : j≤g.length
  · obtain ⟨u,v,q,c⟩ := strongRefund inj bg high j room
    have path := pathAppend (pathAppend p q) t
    rw [opposite,zero_add] at path
    have := valid _ _ path
    exact ⟨List.length_eq_zero_iff.mp (by omega),by omega⟩
  obtain ⟨u,v,q,c⟩ := reverseMany inj bg high j (by omega) (by omega)
  have path := pathAppend (pathAppend p q) t
  rw [opposite,zero_add] at path
  have := valid _ _ path
  omega

def Window (d : G) (f : Nat → G) (c : Nat) :=
  ∃ (h : Nat) (q : Nat → Nat), (c=7 ∧ h=0 ∨ c=8 ∧ h≤5) ∧
    ∀ x, x≤255 → q x≤c ∧ 29*q x≤x+h ∧ x+h+24*c≤29*q x+220 ∧ f x=mul d (q x)+f 0

def Controlled (d : G) (a : Row G) :=
  ∀ x y j, j≤7 → Step a (mul d j) x y → x≤y+52+29*j

theorem control (inj : Long d) (bd : ∀ a∈l++g, Bounded d a)
    (low : ∀ a∈l, Low d a) (high : ∀ a∈g, High d a) (space : 7*l.length<g.length)
    (sum : total (width d) g=8*g.length)
    (ok : Valid (l++g) D) (bill : 2*D=52*l.length+28*g.length) (m : a∈l) : Controlled d a := by
  obtain ⟨b,p⟩ := expose m
  have len := p.length_eq
  rw [List.length_cons] at len
  have sub (a) (m : a∈b) := p.mem_iff.mpr (List.mem_cons_of_mem _ m)
  obtain ⟨i,le,cap,u⟩ := supply (fun a m => bd a (List.mem_append_left _ (sub a m)))
    (fun a m => low a (sub a m))
  intro x y j small move
  obtain ⟨v,w,z,c⟩ := strongRefund inj (fun a m => bd a (List.mem_append_right _ m)) high (j+i) (by omega)
  have t := Path.cons move u
  rw [←mul_add] at t
  have f := pathAppend t z
  rw [opposite] at f
  have := valid_perm (p.append_right g) ok _ _ f
  omega

theorem shortMove (bd : Bounded d a) (low : Low d a) (cost : Controlled d a) :
    a.r≤52 ∧ ∀ x y, x≤255 → y+52<x →
      ∃ i, i≤7 ∧ Step a (mul d i) x y ∧ x≤y+52+29*i := by
  have r := a.len
  have := cost a.hi a.lo 0 (by decide) ⟨a.fit,by have := a.fit; omega,by rw [mul,zero_add,a.eq]⟩
  refine ⟨by omega,?_⟩
  intro x y hx hy
  let z := delta (a.f x) (a.base+a.f y)
  have st : Step a z x y := ⟨hx,by omega,(delta_spec _ _).symm⟩
  obtain ⟨i,k,t⟩ := bd.2 _ (Or.inr ⟨x,y,st,by omega⟩)
  rw [t] at st
  have lim := Nat.le_trans k low
  exact ⟨i,lim,st,cost _ _ i lim st⟩

theorem shortBase (bd : Bounded d a) (low : Low d a) (cost : Controlled d a) :
    ∃ i, i≤7 ∧ a.base=mul (-d) i := by
  have p := (shortMove bd low cost).2
  obtain ⟨j,b,⟨_,_,u⟩,z⟩ := p 255 0 (by decide) (by decide)
  obtain ⟨k,m,⟨_,_,v⟩,y⟩ := p 255 86 (by decide) (by decide)
  obtain ⟨i,n,⟨_,_,w⟩,x⟩ := p 86 0 (by decide) (by decide)
  let r := k+i-j
  refine ⟨r,by unfold r; omega,?_⟩
  rw [w,←add_assoc a.base (mul d i),add_comm a.base (mul d i),add_assoc,←add_assoc,
    ←mul_add,show k+i=j+r by unfold r; omega,mul_add,add_assoc (mul d j)] at v
  have same := cancel _ _ _ (v.symm.trans u)
  rw [←add_assoc,add_comm (mul d r+a.base)] at same
  have eq : mul d r+a.base=0 := cancel (a.base+a.f 0) _ _ (same.trans (rightZero _).symm)
  exact cancel _ _ _ (eq.trans (opposite d r).symm)

#print axioms pinnedSizes
end Slope.Grid
