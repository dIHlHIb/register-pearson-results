import ProfileCompact


namespace RegisterLimit.Readout.Cut
open RegisterLimit.Weighted RegisterLimit.Binary

theorem unwrap {L : Int} (r : Nat → Int) (g : Nat → Nat) (large : 512≤L)
    (p : ∀ i j, i≤255 → j≤255 → g i=g j → ∀ z : Int, (r i-r j)%L=z%L → 0≤z → z≤L/2 → z≤6) :
    ∃ q : Nat → Int, (∀ i j, i≤255 → j≤255 → g i=g j → r i=r j → q i=q j) ∧
      ∀ i j, i≤255 → j≤255 → g i=g j → (r i-r j)%L=(q i-q j)%L ∧ -6≤q i-q j ∧ q i-q j≤6 := by
  classical
  have ex : ∀ c : Nat, ∃ a : Nat, (∃ i, i ≤ 255 ∧ g i = c) → a ≤ 255 ∧ g a = c := by
    intro c
    by_cases h : ∃ i, i ≤ 255 ∧ g i = c
    · obtain ⟨i, hi, e⟩ := h
      exact ⟨i, fun _ => ⟨hi, e⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  let a c := Classical.choose (ex c)
  have ha (c : Nat) := Classical.choose_spec (ex c)
  obtain ⟨q, hq⟩ : ∃ q : Nat → Int, ∀ i, q i = (r i - r (a (g i)) + L/2) % L - L/2 :=
    ⟨fun i => (r i - r (a (g i)) + L/2) % L - L/2, fun _ => rfl⟩
  have aux : ∀ x : Int, L ∣ x - x % L := fun x =>
    ⟨x / L, by have := Int.emod_add_ediv x L; omega⟩
  have step : ∀ i, i ≤ 255 → L ∣ (r i - r (a (g i)) - q i) ∧ -6 ≤ q i ∧ q i ≤ 6 := by
    intro i hi
    obtain ⟨hk, gk⟩ := ha (g i) ⟨i, hi, rfl⟩
    have hqi := hq i
    have hd := aux (r i - r (a (g i)) + L/2)
    change a (g i)≤255 at hk
    change g (a (g i))=g i at gk
    generalize a (g i) = k at hk gk hqi hd ⊢
    have hdv : L ∣ r i - r k - q i := by
      have e : r i - r k - q i = (r i - r k + L/2) - (r i - r k + L/2) % L := by omega
      rw [e]
      exact hd
    have h0 := Int.emod_nonneg (r i - r k + L/2) (show L ≠ 0 by omega)
    have h1 := Int.emod_lt_of_pos (r i - r k + L/2) (show 0 < L by omega)
    have hc : (r i - r k) % L = q i % L := congrDiff.mpr hdv
    have hb : q i ≤ 6 ∧ -6 ≤ q i := by
      by_cases hn : 0 ≤ q i
      · exact ⟨p i k hi hk gk.symm (q i) hc hn (by omega), by omega⟩
      · have := p k i hk hi gk (-q i)
          (by rw [show r k - r i = -(r i - r k) by omega]; exact congrMinus hc)
          (by omega) (by omega)
        exact ⟨by omega, by omega⟩
    exact ⟨hdv, hb.2, hb.1⟩
  refine ⟨q, ?_, ?_⟩
  · intro i j hi hj hg hr
    rw [hq i, hq j, hg, hr]
  · intro i j hi hj hg
    obtain ⟨d1, b1, b1'⟩ := step i hi
    obtain ⟨d2, b2, b2'⟩ := step j hj
    have ea : a (g i) = a (g j) := by rw [hg]
    rw [ea] at d1
    have hdv : L ∣ (r i - r j) - (q i - q j) := by
      have h3 := Int.dvd_sub d1 d2
      have e : r i - r j - (q i - q j)
          = (r i - r (a (g j)) - q i) - (r j - r (a (g j)) - q j) := by omega
      rw [e]
      exact h3
    have hc : (r i - r j) % L = (q i - q j) % L := congrDiff.mpr hdv
    have hw : q i - q j ≤ 6 ∧ -6 ≤ q i - q j := by
      by_cases hn : 0 ≤ q i - q j
      · exact ⟨p i j hi hj hg _ hc hn (by omega), by omega⟩
      · have := p j i hj hi hg.symm (-(q i - q j))
          (by rw [show r j - r i = -(r i - r j) by omega]; exact congrMinus hc)
          (by omega) (by omega)
        exact ⟨by omega, by omega⟩
    exact ⟨hc, hw.2, hw.1⟩

end RegisterLimit.Readout.Cut
