import GroupObstruction
namespace RegisterLimit.Weighted
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero)
open Slope (mul delta delta_eq)
open Readout
attribute [local instance] large small double
variable {s t : List Row} {f : Row} {i j k L d w M : Nat} {r q : Int}
variable {F A B : V Pair10}

/-- A local obstruction to gaining a unit over the supporting line. -/
def Thin (f : Row) := ∃ a : Int → Bool, a 0=true ∧
  (∀ x y, x%8=y%8 → a x=a y) ∧
  (∀ x, xor (a x) (a (x+4))=xor (a 0) (a 4)) ∧
  ∀ x y : Nat, x≤255 → y+52≤x → a (f.m x-f.m y)=false

theorem flatEnd {a : Int → Bool} (origin : a 0=true)
    (period : ∀ x y, x%8=y%8 → a x=a y)
    (step : ∀ x, xor (a x) (a (x+4))=xor (a 0) (a 4))
    {A B C D E : Int}
    (ab : a (B-A)=false) (ac : a (C-A)=false) (ad : a (D-A)=false)
    (ae : a (E-A)=false) (bc : a (C-B)=false) (bd : a (D-B)=false)
    (be : a (E-B)=false) (cd : a (D-C)=false) (ce : a (E-C)=false)
    (de : a (E-D)=false) : (E-A)%8=4 := by
  have clash {x y z : Int} (u : a x=false) (v : a y=false) (l : a z=false)
      (p : z=x-y ∨ z=y-x) : x%4≠y%4 := by
    intro eq
    have ne : z%8≠0 := by
      intro e
      have t := period z 0 (by omega)
      rw [l,origin] at t
      contradiction
    have h := step x
    rw [u,period (x+4) y (by omega),v,origin,period 4 z (by omega),l] at h
    contradiction
  have zb {x : Int} (h : a x=false) : x%8≠0 := by
    intro e
    rw [period x 0 (by omega),origin] at h
    contradiction
  have h1 := clash ae be ab (.inl (by omega))
  have h2 := clash ae ce ac (.inl (by omega))
  have h3 := clash ae de ad (.inl (by omega))
  have h4 := clash be ce bc (.inl (by omega))
  have h5 := clash be de bd (.inl (by omega))
  have h6 := clash ce de cd (.inl (by omega))
  have h7 := clash ae ab be (.inl (by omega))
  have h8 := clash ae ac ce (.inl (by omega))
  have h9 := clash ae ad de (.inl (by omega))
  have t := zb ae
  have m : (E-A)%4=0 := by
    have z : (E-B)%4≠0 ∧ (E-C)%4≠0 ∧ (E-D)%4≠0 := by omega
    omega
  omega

theorem Thin.tail (h : Thin f) {i j : Nat} (b : i≤255)
    (c : j+208≤i) : (f.m i-f.m j)%8=4 := by
  obtain ⟨v,z,p,w,l⟩ := h
  exact flatEnd (A:=f.m j) (B:=f.m (j+52)) (C:=f.m (j+104)) (D:=f.m (j+156))
    (E:=f.m i) z p w (l _ _ (by omega) (by omega)) (l _ _ (by omega) (by omega))
    (l _ _ (by omega) (by omega)) (l _ _ (by omega) (by omega))
    (l _ _ (by omega) (by omega)) (l _ _ (by omega) (by omega))
    (l _ _ (by omega) (by omega)) (l _ _ (by omega) (by omega))
    (l _ _ (by omega) (by omega)) (l _ _ (by omega) (by omega))

#print axioms Thin.tail
end RegisterLimit.Weighted
