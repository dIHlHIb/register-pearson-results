import PlanFour
namespace RegisterLimit
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero cancel)
open Slope (mul mul_add cancelR delta delta_spec delta_eq)
variable {G : Type} [Group G] {S : G → Prop} {u j k : Nat} {g x y : G}
open RegisterLower (Code Fits msg accum)
open Counting (count)
variable {t h N E D : Nat} {v c : Int} {s : List Int}

theorem removeRow (p : 0<s.sum) (e : ∀ i∈s, 0≤i) (hp : 1≤h) (hn : h≤N+1) :
    ∃ w : List Int, w.length=s.length ∧ (∀ i∈w,0≤i) ∧ w.sum<s.sum ∧
      cost N h w≤cost N h s+N := by
  induction s with
  | nil => simp at p
  | cons c l ih =>
    have hc := e c (by simp)
    by_cases j : c=0
    · rw [List.sum_cons,j] at p
      obtain ⟨w,a,b,k,d⟩ := ih (by omega) (fun i hi => e i (by simp [hi]))
      refine ⟨c::w,by simp [a],?_,by rw [List.sum_cons,List.sum_cons];omega,?_⟩
      · intro i hi;rcases List.mem_cons.mp hi with rfl|hi
        · exact hc
        exact b _ hi
      rw [costHead,costHead];omega
    refine ⟨0::l,rfl,?_,by rw [List.sum_cons,List.sum_cons];omega,?_⟩
    · intro i hi;rcases List.mem_cons.mp hi with rfl|hi
      · omega
      exact e _ (by simp [hi])
    rw [costHead,costHead,constantCost hn]
    unfold price;omega

theorem frontierStep (N t E : Nat) (pos : 0<E) :
    frontier N t (E-1)≤frontier N t E+N := by
  obtain ⟨h,s,hp,hn,len,e,le,c⟩ := frontierIff.mpr (Int.le_refl (frontier N t E))
  apply frontierIff.mp
  by_cases j : s.sum≤((E-1:Nat):Int)
  · exact ⟨_,_,hp,hn,len,e,j,by omega⟩
  obtain ⟨w,a,b,d,k⟩ := removeRow (by omega : 0<s.sum) e hp hn
  exact ⟨_,_,hp,hn,a.trans len,b,by omega,by omega⟩

def Achieves (G : Type) [Group G] (t N D : Nat) :=
  ∃ (e : Code G) (d : G → Nat), Register.Works t N D e d

theorem necessary (p : Exponent G E) (ok : Achieves G t N D) :
    ∃ r : Nat, r*r≤1600*(Group.elems (G:=G)).length ∧
      frontier N t E ≤ ((2*D+2*(N*r):Nat):Int) := by
  obtain ⟨_,_,works⟩ := ok
  obtain ⟨r,m,h⟩ := registerLower works p.2.1 p.1
  exact ⟨r,m,frontierIff.mp h⟩

theorem sufficient (p : Exponent G E) (h : frontier N t (E-1)≤((2*D:Nat):Int)) :
    Achieves G t N D := registerUpper p (frontierIff.mpr h)

theorem finiteLaw (G : Type) [Group G] (t N : Nat) :
    ∃ E, Exponent G E ∧
      (∀ D, Achieves G t N D →
        ∃ r : Nat, r*r≤1600*(Group.elems (G:=G)).length ∧
          frontier N t E≤((2*D+2*(N*r):Nat):Int)) ∧
      (∀ D : Nat, frontier N t (E-1)≤((2*D:Nat):Int) → Achieves G t N D) ∧
      frontier N t (E-1)≤frontier N t E+N := by
  obtain ⟨E,e,_⟩ := periodMax G
  exact ⟨E,e,fun _ => necessary e,fun _ => sufficient e,frontierStep N t E e.1⟩

example : frontier 255 256 2047=7192 := by decide
example : frontier 255 256 2016=7936 := by decide
example : frontier 255 256 1023=13104 := by decide
#print axioms finiteLaw
end RegisterLimit
