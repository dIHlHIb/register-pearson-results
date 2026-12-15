import BoundaryClass
namespace WordSum
open UniqueSum UniqueSum.Group
open Slope (mul mul_add delta delta_eq delta_spec cancelR imageLower imageExhaust shortCover)
open RegisterLower (rightZero cancel)
variable {G : Type} [Group G]
variable {A B C : G → Prop} {a b : Row G} {l r t : List (Row G)}
  {d e : G} {i j n m k L J : Nat}
namespace Mixed
variable {X Y D U : G → Prop} {x y z : G} {p q w : List G} {u v b c : Nat}

/- Duplicate the word (4,9,4) modulo 12. -/
namespace Twelve
local instance : Group (Fin 12) := RegisterBridge.cyclicGroup 12

def pref12 (i : Nat) : Fin 12 := if i=0 then 0 else if i=1 then 4 else if i=2 then 1 else 5
def row : Row (Fin 12) where
  n := 3
  long := by decide
  p := pref12
  start := rfl
  distinct := by
    intro i j h u
    unfold pref12
    (repeat' split) <;> first | omega | decide

def choices : List (Fin 12) := [0,1,4,5,9]
def possible : List (Fin 12) := [0,1,2,4,5,6,8,9,10]

theorem cover (v) (h : row.set v) : v ∈ choices := by
  rcases h with rfl|⟨i,j,s,b,e⟩
  · decide
  change j≤3 at b
  have eq : v=pref12 j+ -pref12 i := by
    change pref12 j=v+pref12 i at e
    rw [e,shiftBack]
  rw [eq]
  unfold pref12
  (repeat' split) <;> first | omega | decide

set_option maxHeartbeats 600000 in
theorem example12 :
    Good [] [row,row] ∧ card (joint [] [row,row])=9 ∧
    ¬Lift [] [row,row] ∧ ¬Sub (joint [] [row,row]) := by
  have apart12 : apart row.set row.set := by
    have t : ∀ x y : Fin 12, x∈choices → y∈choices → x+y=0 → x=0 ∧ y=0 := by decide
    exact fun x y u v => t _ _ (cover _ u) (cover _ v)
  have g : Good [] [row,row] := noFree
    ⟨⟨trivial,(nilApart _).symm⟩,by rw [one]; exact apart12⟩
  have eq : joint [] [row,row]=plus row.set row.set := by
    rw [jointNil]
    change plus row.set (reach [row])=_
    rw [one]
  have fit : ∀ z, joint [] [row,row] z → z∈possible := by
    rw [eq]
    rintro _ ⟨x,y,h,u,rfl⟩
    have t : ∀ x y : Fin 12, x∈choices → y∈choices → x+y∈possible := by decide
    exact t _ _ (cover _ h) (cover _ u)
  have ns : ¬Sub (joint [] [row,row]) := by
    intro h
    have one : joint [] [row,row] 1 := by
      rw [eq]; exact subLeft _ (base _) _ (pref row (i:=2) (by decide))
    exact (show (1+1+1 : Fin 12)∉possible by decide) (fit _ (h.add (h.add one one) one))
  have no : ¬Lift [] [row,row] := by
    rintro ⟨d,n,m,v,w,f,e⟩
    cases v
    cases w with
    | @cons _ i j _ c t =>
      cases t with
      | @cons _ k q _ z u =>
        cases u
        obtain ⟨r,a,b,h,p⟩ := c
        obtain ⟨s,l,t,y,m⟩ := z
        have u := h 0 1 (by decide) (by decide)
        have v := y 0 1 (by decide) (by decide)
        have w := h 1 2 (by decide) (by decide)
        have o := h 2 row.n (by decide) (by decide)
        have r' := y 1 row.n (by decide) (by decide)
        apply f (r 1+(r row.n-r 2)+s 1) (by omega) (by omega)
        have e : mul d (r row.n-r 2)=(4 : Fin 12) := by
          apply cancelR _ _ (mul d (r 2))
          rw [←mul_add,Nat.sub_add_cancel (by omega),←p _ (by decide),←p _ (by decide)]
          rfl
        rw [mul_add,mul_add,e,←p _ (by decide),←m _ (by decide)]
        rfl
  have hi : card (joint [] [row,row])≤9 := shortCover _ possible fit
  have low : card (joint [] [row,row])+2>price [] [row,row] :=
    Nat.lt_of_not_ge (fun e => no (inverse g e))
  rw [show price [] [row,row]=10 from rfl] at low
  exact ⟨g,by omega,no,ns⟩

#print axioms example12
end Twelve

end Mixed
end WordSum
