import Steps
namespace RegisterLimit.Readout.Cut
open RegisterLimit.Weighted RegisterLimit.Binary
variable {s t u v : List Row} {f g : Row} {x y a d z M w r : Int} {b c : Bool}
variable {n m k i j Q : Nat}

variable {L C : Int} {h w : Nat}

theorem rawStep {f : Row} (r : Few f 5) (e : Still f) :
    Offer [f] 0 false 52 ∨ Step f := by
  by_cases h52 : Offer [f] 0 false 52
  · exact .inl h52
  refine .inr ?_
  obtain ⟨s1, s2⟩ := e
  have free := r.free (x:=51) (by decide)
  obtain ⟨l, hl, hs⟩ := r
  have off {d : Int} {b : Bool} {x : Int} (i j : Nat) (a : i ≤ 255) (c : j ≤ 255)
      (p : f.m i - f.m j = d) (q : xor (f.bit i) (f.bit j) = b) (v : x ≤ (i:Int) - j) :
      Offer [f] d b x := by
    subst p q
    exact ⟨_, Delta.one f a c, v⟩
  -- same (message, bit) forces distance ≤ 51
  have cv (i j : Nat) (h : i ≤ 255 ∧ j ≤ 255)
      (E : (f.m i, f.bit i) = (f.m j, f.bit j)) : i < j + 52 := by
    obtain ⟨p, q⟩ := Prod.mk.inj E
    refine Classical.byContradiction fun k => h52 ?_
    exact off i j h.1 h.2 (by omega) (by rw [q, Bool.xor_self]) (by omega)
  have pr (i j : Nat) (h : i ≤ 255 ∧ j ≤ 255) (E : l i = l j) :
      (f.m i, f.bit i) = (f.m j, f.bit j) := by
    obtain ⟨p, q⟩ := hs i j h.1 h.2 E
    rw [p, q]
  have close (i j : Nat) (h : i ≤ 255 ∧ j ≤ 255) (E : l i = l j) : i < j + 52 :=
    cv i j h (pr i j h E)
  have bd : ∀ i : Nat, i < 5 → 52 * i ≤ 255 := by intro i h; omega
  have inj : ∀ i j : Nat, i < 5 → j < 5 → l (52 * i) = l (52 * j) → i = j := by
    intro i j hi hj E
    have := close _ _ ⟨by omega, by omega⟩ E
    have := close _ _ ⟨by omega, by omega⟩ E.symm
    omega
  -- every point shares a label with a nearby anchor
  have which (i : Nat) (hi : i ≤ 255) : ∃ a : Nat,
      (a = 0 ∨ a = 52 ∨ a = 104 ∨ a = 156 ∨ a = 208) ∧ l i = l a ∧ i < a + 52 ∧ a < i + 52 := by
    obtain ⟨j, hj, E⟩ := saturated hl (fun j => 52 * j) bd inj hi
    have E' : l i = l (52 * j) := E
    exact ⟨52 * j, by omega, E', close i _ ⟨hi, by omega⟩ E',
      close _ i ⟨by omega, hi⟩ E'.symm⟩
  obtain ⟨a, ha, E1, u1, v1⟩ := which 103 (by omega)
  rcases (show a = 52 ∨ a = 104 by omega) with rfl | rfl
  · obtain ⟨c, hc, E2, u2, v2⟩ := which 51 (by omega)
    rcases (show c = 0 ∨ c = 52 by omega) with rfl | rfl
    · obtain ⟨m1, b1⟩ := hs 51 0 (by omega) (by omega) E2
      obtain ⟨m2, b2⟩ := hs 103 52 (by omega) (by omega) E1
      refine ⟨f.m 103 - f.m 0, xor (f.bit 103) (f.bit 0), free, ?_, ?_⟩
      · exact off 103 0 (by omega) (by omega) rfl rfl (by omega)
      · exact off 51 52 (by omega) (by omega) (by omega)
          (by rw [b1, b2]; exact Bool.xor_comm _ _) (by omega)
    · have := close 103 51 ⟨by omega, by omega⟩ (E1.trans E2.symm)
      exact absurd this (by omega)
  · obtain ⟨c, hc, E2, u2, v2⟩ := which 152 (by omega)
    rcases (show c = 104 ∨ c = 156 by omega) with rfl | rfl
    · have := cv 152 100 ⟨by omega, by omega⟩
        ((pr 152 104 ⟨by omega, by omega⟩ E2).trans
          ((pr 103 104 ⟨by omega, by omega⟩ E1).symm.trans (by rw [s1, s2])))
      exact absurd this (by omega)
    · obtain ⟨d, hd, E3, u3, v3⟩ := which 255 (by omega)
      obtain rfl : d = 208 := by omega
      obtain ⟨g, hg, E4, u4, v4⟩ := which 203 (by omega)
      rcases (show g = 156 ∨ g = 208 by omega) with rfl | rfl
      · obtain ⟨k, hk, E5, u5, v5⟩ := which 204 (by omega)
        rcases (show k = 156 ∨ k = 208 by omega) with rfl | rfl
        · have := close 204 152 ⟨by omega, by omega⟩ (E5.trans E2.symm)
          exact absurd this (by omega)
        · obtain ⟨m1, b1⟩ := hs 203 152 (by omega) (by omega) (E4.trans E2.symm)
          obtain ⟨m2, b2⟩ := hs 204 255 (by omega) (by omega) (E5.trans E3.symm)
          refine ⟨f.m 255 - f.m 152, xor (f.bit 255) (f.bit 152), free, ?_, ?_⟩
          · exact off 255 152 (by omega) (by omega) rfl rfl (by omega)
          · exact off 203 204 (by omega) (by omega) (by omega)
              (by rw [b1, b2]; exact Bool.xor_comm _ _) (by omega)
      · have := close 255 203 ⟨by omega, by omega⟩ (E3.trans E4.symm)
        exact absurd this (by omega)

#print axioms rawStep
end RegisterLimit.Readout.Cut
