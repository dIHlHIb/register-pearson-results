import WeightCut
namespace RegisterLimit.Weighted
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero cancel)
open Slope (mul mul_add delta delta_eq delta_spec)
variable {G : Type} [Group G] {g h x : G} {F Q : G → Bool} {j k m n w b r : Nat}

open RegisterLower (msg)
variable {H : Type} [Group H] {N C P t D : Nat} {L : List Nat}
local instance addWide (G H : Type) [Group G] [Group H] : Group (G×H) := productGroup G H

def other (p : G×H) := p.1=0
theorem sideBound (cap : ParityCap H m) (A : V (G×H)) (p : List (G×H)) (s : Side other p)
    (long : m<p.length) : traceX p A=nilV := by
  have showP : (p.map Prod.snd).map (fun h => ((0:G),h))=p := by
    clear long
    induction p with
    | nil => rfl
    | cons x p ih =>
      rw [List.map_cons,List.map_cons,ih (fun y hy => s _ (by simp [hy]))]
      exact congrArg (fun z => z::p) (Prod.ext (s x (by simp)).symm rfl)
  funext z
  rw [←showP,traceRight]
  exact Bool.eq_false_iff.mpr (fun q => by
    have := cap _ _ _ q;rw [List.length_map] at this;omega)

theorem wideLower (gen : ∀ x, ∃ i, x=mul g i) (zero : mul g (2^b)=0)
    (cap : ParityCap H m) (price : ∀ i, C≤clipped N w i+P*i)
    (ok : Achieves (G×H) t N D) :
    t*C≤2*D+P*(2^b-1+w*m) := by
  classical
  let v := (g,(0:H))
  have zeroH (i) : mul (0:H) i=0 := by
    induction i with
    | zero => rfl
    | succ i ih => rw [mul,ih,zero_add]
  have all : Panel v other := by
    rintro ⟨x,y⟩
    obtain ⟨i,rfl⟩ := gen x
    refine ⟨i,(0,y),rfl,.inr ?_⟩
    unfold v;rw [prodMul,zeroH]
    exact Prod.ext (rightZero _).symm (zero_add _).symm
  have z : mul v (2^b)=0 := by unfold v;rw [prodMul,zero,zeroH];rfl
  obtain ⟨e,dec,result⟩ := ok
  let A (x : G×H) := decide (x=0)
  have init : Budget v other w (2^b-1+w*m) 0 A := by
    intro p side i bound
    by_cases u : m<p.length
    · rw [sideBound cap _ _ side u,(powLin _ _).base]
    have := Nat.mul_le_mul_left w (Nat.le_of_not_lt u)
    exact kill (annihilate z _) (by omega)
  obtain ⟨x,y,u,a,s,l⟩ := panelSpend all price e t init (by simp [A])
  have eq : delta (msg t e x) (msg t e y)=0 := of_decide_eq_true s
  rw [delta_eq,zero_add] at eq
  have := Register.collision result x y u a eq
  rw [Nat.mul_zero] at l;omega

theorem laneLower (price : ∀ i, C≤clipped N w i+P*i)
    (ok : LaneWorks (b::L) t N D) :
    t*C≤2*D+P*(2^b-1+w*slots L) := by
  letI : Group (Fin (2^b)) := RegisterBridge.cyclicGroup (2^b)
  letI : Group (layout L).carrier := (layout L).group
  obtain ⟨d,z,gen⟩ := circleAxis b
  change Achieves (Fin (2^b)×(layout L).carrier) t N D at ok
  exact wideLower gen z (layoutCert L).1 price ok

#print axioms wideLower
#print axioms laneLower

end RegisterLimit.Weighted
