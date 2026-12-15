import TwinLaw
namespace RegisterLimit
variable {N t E h k c j r n : Nat} {x y z : Int} {s : List Int}


theorem unitPrice {c : Int} (hp : 1≤h) (nonneg : 0≤c) : (N:Int)-saving N*c≤price N h c := by
  unfold price
  by_cases z : c=0
  · rw [z,Int.zero_mul,Int.mul_zero];omega
  by_cases u : c=1
  · rw [u,Int.one_mul,Int.mul_one];unfold saving;omega
  have a := Int.mul_le_mul_of_nonneg_left (show 2≤c by omega)
    (show 0≤saving N by unfold saving;omega)
  unfold saving at *;omega

theorem binaryFloor (hp : 1≤h) (le : ∀ x∈s, 0≤x) :
    (N:Int)*s.length-saving N*s.sum≤cost N h s := by
  induction s with
  | nil => simp [cost]
  | cons c l ih =>
    have a := ih (fun x hx => le _ (by simp [hx]))
    have b := unitPrice (N:=N) hp (le c (by simp))
    rw [List.length_cons,List.sum_cons,costHead,Int.natCast_succ,Int.mul_add,Int.mul_one,
        Int.mul_add];omega

theorem firstZone (j : E≤t) : frontier N t E=(N:Int)*t-saving N*E := by
  have a := frontierIff.mp (binaryPlan N E t)
  rw [binaryCost,Nat.min_eq_left j] at a
  obtain ⟨h,s,hp,_,e,g,u,b⟩ := frontierIff.mpr (Int.le_refl (frontier N t E))
  have := binaryFloor (N:=N) hp g
  rw [e] at this
  have := Int.mul_le_mul_of_nonneg_left u (show 0≤saving N by unfold saving;omega)
  omega
#print axioms firstZone


open UniqueSum UniqueSum.Group
open Slope (mul)
local instance gapProd (G H : Type) [Group G] [Group H] : Group (G×H) := productGroup G H

theorem binaryChoice {G : Type} [Group G] (e : Exponent G E) :
    ∃ D : Nat, Achieves G (E-1) N D ∧
      ((2*D:Nat):Int)≤((N:Int)-saving N)*((E-1:Nat):Int)+1 := by
  let v := (N/2)*(E-1)
  have h : ((N:Int)-saving N)*((E-1:Nat):Int)=(v:Int) := by
    unfold v
    rw [Int.natCast_mul,show (N:Int)-saving N=((N/2:Nat):Int) by unfold saving;omega]
  have p := frontierIff.mp (binaryPlan N (E-1) (E-1))
  rw [binaryCost,Nat.min_self,←Int.sub_mul,h] at p
  rw [h]
  exact ⟨(v+1)/2,sufficient e (by omega),by omega⟩

/-- Matching order in both alphabet size and the ratio M/min(t,E). -/
theorem linearGap (N E k : Nat) (kp : 2≤k) (ep : 0<E) (div : k∣E) :
    ∃ (G : Type) (g : Group G) (D : Nat), g.elems.length=E*k ∧ Exponent G E ∧
      Achieves G (E-1+(k-1)) N D ∧
      ((2*D:Nat):Int)+saving N*((k:Int)-2)≤frontier N (E-1+(k-1)) E+2 := by
  letI : NeZero E := ⟨by omega⟩
  letI : NeZero k := ⟨by omega⟩
  letI : Group (Fin E) := RegisterBridge.cyclicGroup E
  letI : Group (Fin k) := RegisterBridge.cyclicGroup k
  have e := cyclicExp E
  have f := cyclicExp k
  have kill : Kills (Fin k) E := by
    obtain ⟨d,eq⟩ := div
    intro x;rw [eq,←timesMul,f.2.1 x,timesZero]
  obtain ⟨D,t,u⟩ := binaryChoice (N:=N) e
  obtain ⟨d,r,v⟩ := binaryChoice (N:=N) f
  refine ⟨Fin E×Fin k,productGroup _ _,D+d,?_,prodExp e kill,t.join r,?_⟩
  · rw [prodSize]
    have a : (Group.elems (G:=Fin E)).length=E := RegisterBridge.order E
    have b : (Group.elems (G:=Fin k)).length=k := RegisterBridge.order k
    rw [a,b]
  have z : ((k:Int)-2)=((E-1+(k-1):Nat):Int)-E := by omega
  rw [firstZone (by omega : E≤E-1+(k-1)),z,Int.mul_sub,Int.natCast_add,
      Int.mul_add,Int.mul_add,Nat.mul_add]
  rw [Int.sub_mul] at u v
  omega
#print axioms linearGap
end RegisterLimit
