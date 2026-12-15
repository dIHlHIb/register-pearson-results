import CrossHigh
namespace Slope.Grid
open UniqueSum UniqueSum.Group Reserve
open RegisterLower (rightZero cancel)
variable {G : Type} [Group G] {d : G} {a c : Row G} {l b g r t s : List (Row G)}
  {i j k n m u v x y p w D : Nat}
variable {f : Nat → Nat}

variable {ρ : Nat}

theorem pricedRefund (inj : Long d) (bd : ∀ a∈l, Bounded d a) (high : ∀ a∈l, High d a)
    (same : ∀ a∈l, a.r=ρ) (j : Nat) (room : j≤l.length) :
    ∃ u v, Path l (mul (-d) j) u v ∧ ρ*l.length+v≤u+(ρ+1)*j := by
  induction l generalizing j with
  | nil =>
    simp at room
    subst j
    exact ⟨0,0,.nil,by simp [total]⟩
  | cons a l ih =>
    have A := bd a (by simp)
    have B := high a (by simp)
    have := same a (by simp)
    have rest := ih (fun b h => bd b (by simp [h])) (fun b h => high b (by simp [h]))
      (fun b h => same b (by simp [h]))
    rw [List.length_cons] at room ⊢
    rw [Nat.mul_succ]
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
      rw [Nat.mul_succ (ρ+1)]
      obtain ⟨u,v,p,c⟩ := rest j (by omega)
      obtain ⟨x,y,st,cost⟩ := reverse inj A B (k:=1) (by omega) (by omega)
      have t := Path.cons st p
      rw [←mul_add,Nat.add_comm 1 j] at t
      exact ⟨_,_,t,by omega⟩



def Limit (d : G) (a : Row G) (ρ : Nat) :=
  ∀ x y j, j≤7 → Step a (mul d j) x y → x+(ρ+1)*(7-j)≤y+255

theorem Crossing.limit (h : Crossing d l g k D) (lo : 28≤ρ) (hi : ρ≤30)
    (same : ∀ a∈g, a.r=ρ) (m : a∈l) : Limit d a ρ := by
  obtain ⟨b,p⟩ := expose m
  have len := p.length_eq
  have := h.mg
  have := h.ml
  have := h.bill
  rw [List.length_cons] at len
  have sub (a) (m : a∈b) := p.mem_iff.mpr (List.mem_cons_of_mem _ m)
  obtain ⟨i,le,cap,u⟩ := supply (fun a m => h.bd a (List.mem_append_left _ (sub a m)))
    (fun a m => h.lo a (sub a m))
  intro x y j small move
  obtain ⟨v,w,z,c⟩ := pricedRefund h.inj (fun _ m => h.bound m) h.hi same (j+i) (by omega)
  have t := Path.cons move u
  rw [←mul_add] at t
  have f := pathAppend t z
  rw [opposite] at f
  have := valid_perm (p.append_right g) h.valid _ _ f
  rcases rates lo hi with rfl|rfl|rfl <;> omega

theorem Limit.control (p : Limit d a ρ) (lo : 28≤ρ) (hi : ρ≤30) : Controlled d a := by
  intro x y j b m
  have := p _ _ _ b m
  rcases rates lo hi with rfl|rfl|rfl <;> omega


theorem Limit.low (p : Limit d a ρ) (lo : 28≤ρ) (hi : ρ≤30) (inj : Long d)
    (bd : Bounded d a) (low : Low d a) (zero : a.base=0) : CrossRow d ρ a.f 7 := by
  obtain ⟨h,q,o,lab⟩ := lowWindow inj bd low (p.control lo hi) zero
  have : h=0 := by omega
  subst h
  obtain ⟨le,_,v,last⟩ := lab 255 (by decide)
  rw [show q 255=7 by omega] at last
  refine ⟨0,q,.inl ⟨rfl,rfl⟩,?_⟩
  intro x hx
  obtain ⟨b,_,_,eq⟩ := lab x hx
  have left := p x 0 (q x) b ⟨hx,by decide,by rw [zero,zero_add,eq]⟩
  have right := p 255 x (7-q x) (by omega) ⟨by decide,hx,by
    rw [zero,zero_add,eq,←add_assoc,←mul_add,Nat.sub_add_cancel b,last]⟩
  refine ⟨b,?_,?_,eq⟩ <;> rcases rates lo hi with rfl|rfl|rfl <;> omega

theorem crossSlots {f : Nat → G} (lo : 28≤ρ) (hi : ρ≤30) (inj : Long d)
    (w : CrossRow d ρ f n) : slots d f=n := by
  obtain ⟨h,q,a,b⟩ := w
  obtain ⟨le,x,y,eq⟩ := b 255 (by decide)
  unfold slots
  rcases a with a|a
  · rw [if_neg]
    · omega
    intro eight
    exact inj _ _ (by omega : q 255<8) (by decide) (cancelR _ _ _ (eq.symm.trans eight))
  have : q 255=8 := by rcases rates lo hi with rfl|rfl|rfl <;> omega
  rw [if_pos (by rw [eq,this])]
  omega

#print axioms Crossing.limit
#print axioms Limit.low

end Slope.Grid
