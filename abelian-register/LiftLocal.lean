import LiftPad
namespace RegisterLimit.Readout
open RegisterLimit.Weighted
variable {s t u v : List Row} {f g : Row} {x y a d z : Int} {b c : Bool}
variable {n m k : Nat}

variable {Q : Nat} {p q : List Duo} {i j : Duo}

theorem wideUpper (h : Calibrated Q (s++t)) (l : s.length≤16) (M : Same s d a)
    (low : -255*(s.length:Int)≤a) (div : 8 ∣ d)
    (u : x≤8*(Q:Int)) (same : d%(16*(Q:Int))=x%(16*(Q:Int))) :
    x≤4*(s.length:Int)+13 := by
  apply Classical.byContradiction
  intro bad
  have := h.big
  have g : d%8=x%8 := congrDown same ⟨2*Q,by omega⟩
  have b : (8:Int) ∣ x := by omega
  obtain ⟨k,e⟩ := h.dim
  have close (m : Nat) (y : Int) (v : (y-8*(m:Int))%(16*(Q:Int))=0) :
      (16*(Q:Int)) ∣ d+y-(x+8*(m:Int)) := by
    rw [show d+y-(x+8*(m:Int))=d-x+(y-8*(m:Int)) by omega]
    exact Int.dvd_add (congrDiff.mp same) (Int.dvd_iff_emod_eq_zero.mpr v)
  by_cases r : x≤4*(Q:Int)
  · let m := ((8*(Q:Int)-x)/8).toNat
    have z : x+8*(m:Int)=8*(Q:Int) := by unfold m;omega
    apply widePad (k:=k+3) h l M low m (by omega) (by omega)
    · rw [widePower e];change _≤8*Q;omega
    intro y v
    have w := close m y v
    rw [z] at w
    rw [wideInt e 3]
    change 8*(Q:Int) ∣ d+y
    have u' := Int.dvd_trans (show 8*(Q:Int) ∣ 16*(Q:Int) from ⟨2,by omega⟩) w
    simpa using Int.dvd_add u' (Int.dvd_refl _)
  let m := ((16*(Q:Int)-x)/8).toNat
  have z : x+8*(m:Int)=16*(Q:Int) := by unfold m;omega
  apply widePad (k:=k+4) h l M low m (by omega) (by omega)
  · rw [widePower e];change _≤16*Q;omega
  intro y v
  have w := close m y v
  rw [z] at w
  rw [wideInt e 4]
  change 16*(Q:Int) ∣ d+y
  simpa using Int.dvd_add w (Int.dvd_refl _)

/-- Local restriction on every comparison changing up to sixteen rows. -/
theorem Calibrated.short (h : Calibrated Q s) (r : Within t s) (l : t.length≤16)
    (X : Run t x d b) (Y : Run t y a b) (div : 8 ∣ d-a) :
    ∃ z : Int, (d-a)%(16*(Q:Int))=z%(16*(Q:Int)) ∧
      -4*(t.length:Int)-13≤z ∧ z≤4*(t.length:Int)+13 := by
  obtain ⟨u,r⟩ := r
  have := h.big
  have := inputRange X
  have := inputRange Y
  let z := (d-a+8*(Q:Int))%(16*(Q:Int))-8*Q
  have e : (d-a)%(16*(Q:Int))=z%(16*(Q:Int)) := by
    apply congrDiff.mpr
    rw [show d-a-z=16*(Q:Int)*((d-a+8*(Q:Int))/(16*Q)) by
      unfold z;have := Int.ediv_add_emod (d-a+8*(Q:Int)) (16*Q);omega]
    exact Int.dvd_mul_right _ _
  have upper : z≤8*(Q:Int) := by
    unfold z;have := Int.emod_lt_of_pos (d-a+8*(Q:Int)) (show 0<16*(Q:Int) by omega);omega
  have lower : -z≤8*(Q:Int) := by
    unfold z;have := Int.emod_nonneg (d-a+8*(Q:Int)) (show 16*(Q:Int)≠0 by omega);omega
  have p := wideUpper (d:=d-a) (a:=x-y) (h.perm r) l
    ⟨_,_,_,_,_,X,Y,rfl,Int.le_refl _⟩ (by omega) div upper e
  have q := wideUpper (d:=a-d) (a:=y-x) (h.perm r) l
    ⟨_,_,_,_,_,Y,X,rfl,Int.le_refl _⟩ (by omega) (by omega) lower
    (by rw [show a-d= -(d-a) by omega];exact congrMinus e)
  exact ⟨z,e,by omega,p⟩

#print axioms Calibrated.short
end RegisterLimit.Readout
