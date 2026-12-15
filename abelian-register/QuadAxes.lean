import LayerByte
namespace RegisterLimit.Weighted
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero cancel)
open Slope (mul mul_add delta delta_eq delta_spec)
variable {G : Type} [Group G] {g h x : G} {F Q : G → Bool} {j k m n w b r : Nat}

variable {H : Type} [Group H] {p : List G}
def Tests (p : List G) := ∀ A : V G, (∀ g∈p, dr g A=nilV) → ∀ x, A x=A 0
def Few (G : Type) [Group G] (m : Nat) := ∃ p : List G, p.length=m ∧ Tests p

theorem constant (z : ∀ x, dr x F=nilV) (y : G) : F y=F 0 := by
  have a : F 0=F (0+y) := congrFun (eqV (z y)) 0
  rwa [zero_add,eq_comm] at a

theorem cycled (g : G) (gen : ∀ x, ∃ i, x=mul g i) : Few G 1 := by
  refine ⟨[g],rfl,?_⟩
  intro F h x
  have a := eqV (h g (by simp))
  obtain ⟨i,rfl⟩ := gen x
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [mul,add_comm]
    exact (congrFun a.symm _).trans ih

local instance quadProd (G H : Type) [Group G] [Group H] : Group (G×H) := productGroup G H

theorem combineTests (u : Few G j) (v : Few H k) : Few (G×H) (j+k) := by
  obtain ⟨p,rfl,a⟩ := u
  obtain ⟨q,rfl,b⟩ := v
  refine ⟨(p.map (fun x => (x,(0:H))))++(q.map (fun y => ((0:G),y))),by simp,?_⟩
  rintro F h ⟨x,y⟩
  have l := a (fun z => F (z,y)) (by
    intro g mem
    have z := h (g,0) (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨g,mem,rfl⟩)))
    funext i
    have e := congrFun z (i,y)
    change xor (F (i,y)) (F (i+g,y+0))=false at e
    rw [rightZero] at e
    exact e) x
  have r := b (fun z => F (0,z)) (by
    intro g mem
    have z := h (0,g) (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨g,mem,rfl⟩)))
    funext i
    have e := congrFun z (0,i)
    change xor (F (0,i)) (F (0+0,i+g))=false at e
    rw [rightZero] at e
    exact e) y
  exact l.trans r

theorem laneTests (L : List Nat) : @Few (layout L).carrier (layout L).group L.length := by
  induction L with
  | nil =>
    refine ⟨[],rfl,?_⟩
    intro F _ x
    exact congrArg F (Subsingleton.elim (α:=Fin 1) _ _)
  | cons b l ih =>
    letI : Group (Fin (2^b)) := RegisterBridge.cyclicGroup (2^b)
    letI : Group (layout l).carrier := (layout l).group
    obtain ⟨d,_,gen⟩ := circleAxis b
    rw [List.length_cons,Nat.add_comm]
    exact combineTests (G:=Fin (2^b)) (H:=(layout l).carrier) (cycled d gen) ih
#print axioms laneTests

end RegisterLimit.Weighted
