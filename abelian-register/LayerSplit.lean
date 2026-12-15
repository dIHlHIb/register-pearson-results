import LayerBands
namespace RegisterLimit.Weighted
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero cancel)
open Slope (mul mul_add delta delta_eq delta_spec)
variable {G : Type} [Group G] {g h x : G} {F Q : G → Bool} {j k m n w b r : Nat}

open RegisterLower (Code msg)
variable {H : Type} [Group H] {N t u v A B R D : Nat}
local instance addProduct (G H : Type) [Group G] [Group H] : Group (G×H) := productGroup G H

def Into (G H : Type) [Group G] [Group H] :=
  ∃ (f : G → H) (d : H → G), f 0=0 ∧ (∀ x y, f (x+y)=f x+f y) ∧ ∀ x, d (f x)=x

theorem transport (map : Into G H) (ok : Achieves G t N D) : Achieves H t N D := by
  obtain ⟨f,d,z,h,p⟩ := map
  obtain ⟨e,m,q⟩ := ok
  let enc : Code H := fun i a => f (e i a)
  refine ⟨enc,fun y => m (d y),?_⟩
  intro x hx
  have eq (r : Nat) : msg r enc x=f (msg r e x) := by
    induction r with
    | zero => exact z.symm
    | succ r ih =>
      change f (e r (x r))+msg r enc x=f (e r (x r)+msg r e x)
      rw [ih,h]
  rw [eq]
  dsimp only
  rw [p];exact q x hx

def Merge (X Y Z : Device) :=
  @Into (X.carrier×Y.carrier) Z.carrier
    (@productGroup X.carrier Y.carrier X.group Y.group) Z.group

theorem tack {X Y Z : Device} (p : Merge X Y Z) (U : Device) :
    Merge (connect U X) Y (connect U Z) := by
  letI : Group X.carrier := X.group
  letI : Group Y.carrier := Y.group
  letI : Group Z.carrier := Z.group
  letI : Group U.carrier := U.group
  obtain ⟨f,d,z,h,k⟩ := p
  change Into ((U.carrier×X.carrier)×Y.carrier) (U.carrier×Z.carrier)
  refine ⟨fun e => (e.1.1,f (e.1.2,e.2)),fun e => ((e.1,(d e.2).1),(d e.2).2),
    Prod.ext rfl z,fun a b => Prod.ext rfl (h (a.1.2,a.2) (b.1.2,b.2)),?_⟩
  intro x;dsimp only;rw [k]

theorem joinList (L M : List Nat) : Merge (layout L) (layout M) (layout (L++M)) := by
  induction L with
  | nil =>
    letI : Group (layout M).carrier := (layout M).group
    letI : Group (layout []).carrier := (layout []).group
    change Into ((layout []).carrier×(layout M).carrier) (layout M).carrier
    exact ⟨Prod.snd,fun y => (0,y),rfl,fun _ _ => rfl,
      fun e => Prod.ext (Subsingleton.elim (α:=Fin 1) _ _) rfl⟩
  | cons a l ih => exact tack ih (lane a)

theorem layeredLanes {L M : List Nat}
    (hu : 0<u) (hv : 0<v) (plan : Plan N u v t A B R)
    (l : A≤slots L) (r : B≤slots M) (cost : R≤2*D) :
    LaneWorks (L++M) t N D := by
  letI : Group (layout L).carrier := (layout L).group
  letI : Group (layout M).carrier := (layout M).group
  letI : Group (layout (L++M)).carrier := (layout (L++M)).group
  have j : Into ((layout L).carrier×(layout M).carrier) (layout (L++M)).carrier := joinList L M
  exact transport j (layered (layoutCert L).2 (layoutCert M).2 hu hv plan l r cost)
#print axioms joinList
#print axioms layeredLanes

end RegisterLimit.Weighted
