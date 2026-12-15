import ExponentLaw
namespace RegisterLimit
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero cancel)
open Slope (mul mul_add cancelR delta delta_spec delta_eq)
variable {G : Type} [Group G] {S : G → Prop} {u j k : Nat} {g x y : G}
open RegisterLower (Code Fits msg accum)
open Counting (count)
variable {t h N E D : Nat} {v c : Int} {s : List Int}

variable {H : Type} [Group H]

def productGroup (G H : Type) [Group G] [Group H] : Group (G×H) where
  add x y := (x.1+y.1,x.2+y.2)
  zero := (0,0)
  neg x := (-x.1,-x.2)
  add_assoc x y z := Prod.ext (add_assoc _ _ _) (add_assoc _ _ _)
  add_comm x y := Prod.ext (add_comm _ _) (add_comm _ _)
  zero_add x := Prod.ext (zero_add _) (zero_add _)
  neg_add x := Prod.ext (neg_add _) (neg_add _)
  elems := Group.elems.flatMap (fun x => Group.elems.map (fun y => (x,y)))
  nodup := by
    apply List.pairwise_flatMap.mpr
    constructor
    · intro _ _
      apply List.pairwise_map.mpr
      exact List.Pairwise.imp (fun h e => h (congrArg Prod.snd e)) Group.nodup
    apply List.Pairwise.imp _ (Group.nodup (G:=G))
    intro x y ne a ha b hb e
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
    exact ne (congrArg Prod.fst e)
  complete p := List.mem_flatMap.mpr ⟨_,complete p.1,List.mem_map.mpr ⟨_,complete p.2,rfl⟩⟩

local instance prod (G H : Type) [Group G] [Group H] : Group (G×H) := productGroup G H

theorem prodSize (G H : Type) [Group G] [Group H] :
    (productGroup G H).elems.length =
      (Group.elems (G:=G)).length*(Group.elems (G:=H)).length := by
  change ((Group.elems (G:=G)).flatMap (fun x => (Group.elems (G:=H)).map (fun y => (x,y)))).length=_
  induction (Group.elems (G:=G)) with
  | nil => simp
  | cons x l ih => rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem prodMul (x : G) (y : H) (n : Nat) : mul (x,y) n=(mul x n,mul y n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [mul,ih];rfl

theorem prodExp (e : Exponent G E) (f : Kills H E) : Exponent (G×H) E := by
  refine ⟨e.1,?_,?_⟩
  · rintro ⟨x,y⟩
    rw [prodMul,e.2.1 x,f y];rfl
  intro i h
  apply e.2.2 i
  intro x
  have t := h (x,(0:H))
  rw [prodMul] at t
  exact congrArg Prod.fst t

section
variable (b : Nat) [NeZero b]
local instance cyc : Group (Fin b) := RegisterBridge.cyclicGroup b

theorem cycTimes (x : Fin b) (n : Nat) : (mul x n).val = x.val*n%b := by
  induction n with
  | zero => change (0:Fin b).val=_;simp
  | succ n ih =>
    rw [mul,Fin.val_add,ih,Nat.add_mod_mod,Nat.mul_succ,Nat.add_comm]

theorem cyclicExp : Exponent (Fin b) b := by
  refine ⟨Nat.pos_of_ne_zero (NeZero.ne b),?_,?_⟩
  · intro x
    apply Fin.ext
    rw [cycTimes,Nat.mul_mod_left];rfl
  intro k h
  have e := congrArg Fin.val (h (Fin.ofNat' b 1))
  rw [cycTimes,Fin.val_ofNat',Nat.mod_mul_mod,Nat.one_mul] at e
  exact Nat.dvd_of_mod_eq_zero e
end

#print axioms prodExp
#print axioms cyclicExp
end RegisterLimit
