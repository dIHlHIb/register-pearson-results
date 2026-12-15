import CrossPair
namespace Slope.Grid
open UniqueSum UniqueSum.Group Reserve
open RegisterLower (rightZero cancel)
variable {G : Type} [Group G] {d : G} {a c : Row G} {l b g r t s : List (Row G)}
  {i j k n m u v x y p w D : Nat}
variable {f : Nat → Nat}

variable {ρ : Nat}

def CrossRow (d : G) (ρ : Nat) (f : Nat → G) (m : Nat) :=
  ∃ (h : Nat) (q : Nat → Nat), (m=7 ∧ h=0 ∨ m=8 ∧ h≤ρ) ∧
    ∀ x, x≤255 → q x≤m ∧ (ρ+1)*q x≤x+h ∧
      x+h+(248-8*ρ)*m≤(ρ+1)*q x+ρ+8*(248-8*ρ) ∧ f x=mul d (q x)+f 0

theorem rates (lo : 28≤ρ) (hi : ρ≤30) : ρ=28 ∨ ρ=29 ∨ ρ=30 := by omega

theorem Crossing.high (h : Crossing d l g k D)
    (same : ∀ a∈g, a.r=ρ) (m : a∈g) : CrossRow d ρ a.f 8 := by
  obtain ⟨b,p⟩ := expose m
  have len := p.length_eq
  have := h.mg
  cases b with
  | nil => simp at len; omega
  | cons c t =>
    have w := h.reorder p
    have ha := same a m
    have hc := same c (p.mem_iff.mpr (by simp))
    have data := h.data m
    obtain ⟨wid,reg,_,f,fill,last,label⟩ := decoded h.inj (h.bound m) (h.hi a m).2
    have move (x y k) (hx : x≤255) (hy : y≤255) (jump : f y=f x+k) :
        Step a (mul (-d) k) x y := by
      refine ⟨hx,hy,?_⟩
      rw [reg.1,zero_add,label x hx,label y hy,jump,Nat.add_comm (f x),mul_add,←add_assoc,
        ←add_assoc,add_comm (mul (-d) _),opposite,zero_add]
    have rev (x y k) (hx : x≤255) (hy : y≤255) (pos : 1≤k) (small : k≤2) (jump : f y=f x+k) :
        x+(ρ+1)*k≤y+ρ := by
      rcases (by omega : k=1 ∨ k=2) with rfl|rfl
      · have := w.reverseOne (move _ _ _ hx hy jump)
        omega
      have := w.reverseTwo (move _ _ _ hx hy jump)
      omega
    obtain ⟨u,cap,phase⟩ := highStep (ρ:=ρ) (by omega) h.inj fill label (by omega) rev
    have eq := cancelR _ _ _ ((phase 255 (by decide)).symm.trans (label _ (by decide)))
    have bound := rates (ρ:=ρ) (by omega) (by omega)
    have lim : (255+u)/(ρ+1)≤8 := by
      apply Nat.le_of_not_gt
      intro gt
      exact h.inj _ _ (show f 255<(255+u)/(ρ+1) by omega)
        (Nat.le_trans (Nat.div_le_self _ _) (by omega)) eq.symm
    refine ⟨u,fun x => (x+u)/(ρ+1),.inr ⟨rfl,cap⟩,fun x hx => ⟨?_,?_,?_,phase x hx⟩⟩
      <;> dsimp only <;> rcases bound with rfl|rfl|rfl <;> omega

#print axioms Crossing.high

end Slope.Grid
