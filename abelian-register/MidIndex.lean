import MidAchieve
namespace RegisterLimit
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero cancel)
open Slope (mul mul_add cancelR delta delta_spec delta_eq)
variable {G : Type} [Group G] {S : G → Prop} {u j k : Nat} {g x y : G}
variable {r l w : List (Nat → G)} {N E n D : Nat} {f : Nat → G}

open WordSum (Free ray)
open WordSum.Mixed (total sums valid bottom)
variable {p a : List G} {t M : Nat}

def Noncyclic (G : Type) [Group G] := ¬ ∃ x : G, ∀ y : G, ∃ i : Nat, y=mul x i

theorem killsProper (kp : 0<k) (kill : Kills G k) (lt : k<sizeOfGroup G) : Noncyclic G := by
  rintro ⟨x,h⟩
  have b : card (fun _ : G => True)≤((List.range k).map (mul x)).length := by
    apply Slope.shortCover
    intro y _
    obtain ⟨i,rfl⟩ := h y
    have t := congrArg (mul x) (Nat.div_add_mod i k)
    rw [mul_add,←timesMul,kill,timesZero,zero_add] at t
    exact List.mem_map.mpr ⟨i%k,List.mem_range.mpr (Nat.mod_lt i kp),t⟩
  simp only [List.length_map,List.length_range] at b
  have c : card (fun _ : G => True)=sizeOfGroup G := by simp [card,sizeOfGroup]
  omega

theorem halfIndex (p : Exponent G E) (n : Noncyclic G) : 2*E≤sizeOfGroup G := by
  obtain ⟨d,h⟩ := p.element
  let T := Slope.imageN (mul d) E
  have a : E≤card T := Slope.imageLower (mul d) E
    (fun i j ij hj e => Nat.ne_of_lt ij (h.distinct _ _ (by omega) hj e))
  by_cases b : 2*E≤sizeOfGroup G
  · exact b
  apply False.elim
  apply n
  refine ⟨d,?_⟩
  intro y
  have w := inclExcl T (fun z => T (y+z))
  rw [translateCard] at w
  have c : card (fun z => T z ∨ T (y+z))≤sizeOfGroup G := bound _
  have s : ∃ z, T z ∧ T (y+z) := by
    apply Classical.byContradiction
    intro f
    have e := Slope.shortCover (fun z => T z ∧ T (y+z)) []
      (fun z t => (f ⟨z,t⟩).elim)
    simp only [List.length_nil] at e;omega
  obtain ⟨_,⟨i,hi,rfl⟩,j,_,eq⟩ := s
  exact ⟨j+E-i,cancelR _ _ (mul d i) (by
    rw [eq,←mul_add,Nat.sub_add_cancel (by omega),mul_add,p.2.1,rightZero])⟩

theorem halfOrder (n : Noncyclic G) (o : Achieves G t N D) :
    N*t≤2*D+slack N*(sizeOfGroup G/2) := by
  obtain ⟨e,p,_⟩ := periodMax G
  have h := halfIndex p n
  have z := davenportBound (davenportHalf p) o
  rwa [show max e (sizeOfGroup G/2+1)-1=sizeOfGroup G/2 by omega] at z
#print axioms halfOrder

local instance indexProd (G H : Type) [Group G] [Group H] : Group (G×H) := productGroup G H

def NoncyclicAtMost (t N D M : Nat) :=
  ∃ (G : Type) (_ : Group G), sizeOfGroup G≤M ∧ Noncyclic G ∧ Achieves G t N D

/-- For each even k ≥ 2, every noncyclic group up to 2k states is covered. -/
theorem evenIndex (kp : 2≤k) (even : 2∣k) (many : k≤t) :
    NoncyclicAtMost t N D (2*k) ↔ N*t≤2*D+slack N*k := by
  constructor
  · rintro ⟨G,g,h,n,o⟩
    have := halfOrder n o
    have := Nat.mul_le_mul_left (slack N) (show sizeOfGroup G/2≤k by omega)
    omega
  intro cost
  letI : NeZero k := ⟨by omega⟩
  letI : Group (Fin k) := RegisterBridge.cyclicGroup k
  letI : Group (Fin 2) := RegisterBridge.cyclicGroup 2
  have e := cyclicExp k
  have f := cyclicExp 2
  have kill : Kills (Fin 2) k := by
    obtain ⟨d,eq⟩ := even
    intro x;rw [eq,←timesMul,f.2.1 x,timesZero]
  have h : sizeOfGroup (Fin k×Fin 2)=2*k := by
    change (productGroup (Fin k) (Fin 2)).elems.length=_
    rw [prodSize]
    have a : (Group.elems (G:=Fin k)).length=k := RegisterBridge.order k
    have b : (Group.elems (G:=Fin 2)).length=2 := RegisterBridge.order 2
    rw [a,b,Nat.mul_comm]
  have b := (exactBits e).join (exactBits f)
  rw [show k-1+(2-1)=k by omega] at b
  exact ⟨Fin k×Fin 2,inferInstance,Nat.le_of_eq h,
    killsProper e.1 (prodExp e kill).2.1 (by omega),liftBits b many cost⟩

example : Register.Feasible 256 255 16320 256 := (statesExact (by decide) (by decide)).mpr (by decide)
example : ¬Register.Feasible 256 255 16319 256 := fun h =>
  (by decide : ¬255*256≤2*16319+slack 255*(256-1)) ((statesExact (by decide) (by decide)).mp h)
example : NoncyclicAtMost 256 255 24448 256 := (evenIndex (k:=128)
  (by decide) (by decide) (by decide)).mpr (by decide)
example : ¬NoncyclicAtMost 256 255 24447 256 := fun h =>
  (by decide : ¬255*256≤2*24447+slack 255*128) ((evenIndex (k:=128)
  (by decide) (by decide) (by decide)).mp h)
#print axioms evenIndex
end RegisterLimit
