import StableLimit
namespace RegisterLimit.Readout
open RegisterLimit.Weighted
variable {s t u v : List Row} {f g : Row} {x y a d z : Int} {b c : Bool}
variable {n m k : Nat}

variable {Q i j : Nat} {r w : Int}

theorem Same.zeroStep (h : Calibrated Q s) (p : Within t s) (len : t.length≤16)
    (low : Same t x a) (step : (2*(Q:Int)) ∣ x) : (16*(Q:Int)) ∣ x := by
  have := h.big
  obtain ⟨_,_,_,_,_,X,Y,rfl,_⟩ := low
  obtain ⟨z,r,l,u⟩ := h.short p len X Y (Int.dvd_trans (downEight h) step)
  have v := congrDown r (show 2*(Q:Int) ∣ 16*(Q:Int) from ⟨8,by omega⟩)
  rw [Int.dvd_iff_emod_eq_zero.mp step] at v
  have := nearUnique (y:=0) (v.symm.trans (Int.zero_emod _).symm) (by omega) (by omega)
  rw [Int.dvd_iff_emod_eq_zero,r,this,Int.zero_emod]

/-- Any short comparison with a complementary top path can use the
    optimal collision in the remaining half. -/
theorem balance (h : Calibrated Q s) (fit : ExactFit Q s) (p : Within t s)
    (len : t.length=2*n) (small : n≤8) (high : TopPath Q n t) (low : Same t x a)
    (step : (2*(Q:Int)) ∣ x) : a≤102*(n:Int) := by
  have l := Same.zeroStep h p (by omega) low step
  obtain ⟨u,v⟩ := p
  have := h.big
  obtain ⟨j,m,k,o⟩ := (cohort h).after (k:=2*(Q-n)+3) v (by omega)
  have r : Within u s := ⟨t,List.perm_append_comm.trans v⟩
  obtain ⟨y,b,c,⟨d,g,e⟩,H⟩ := twoPaths (n:=Q-n) h (m.trans r) (by omega) o
  have big : TopPath Q Q (t++y) := by
    have := high.add (show TopPath Q (Q-n) y from H)
    rwa [Nat.add_sub_of_le (by omega)] at this
  have w : Within (t++y) s := by
    obtain ⟨z,q⟩ := b.trans m
    exact ⟨z,by rw [List.append_assoc];exact (q.append_left t).trans v⟩
  have := halfBound h fit w (by rw [List.length_append];omega) big (low.append g)
    (Int.dvd_add l (Int.dvd_iff_emod_eq_zero.mpr e))
  omega

#print axioms balance
end RegisterLimit.Readout
