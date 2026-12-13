import PlateauBase
import PlateauBad
import PlateauFull
import SlopeDual

namespace Slope
open UniqueSum UniqueSum.Group
variable {N c r D : Nat} {G : Type} [Group G] {d : G}

def Generates (d : G) :=
  ∀ x : G, ∃ j, j < (Group.elems (G:=G)).length ∧ x=mul d j

def Aligned (N r : Nat) (d : G) (f : Nat → G) :=
  ∀ x, x≤N → f x=mul d (x/(r+1))+f 0

theorem coverFull {l : List (RowN N G)}
    (all : ∀ a ∈ l, Full c r a d) : Span l d (c*l.length) := by
  have eq : total q l=c*l.length := by
    induction l with
    | nil => simp [total]
    | cons a l ih =>
      have same := (all a (by simp)).2.1
      have rest := ih (fun b hb => all b (by simp [hb]))
      change q a + total q l = c*(l.length+1)
      rw [Nat.mul_succ,same,rest,Nat.add_comm]
  rw [←eq]
  exact (straightSpan (fun a ha => (all a ha).2.2.2)).1

/-- Once enough positions agree with a filled common grid, all the
    remaining positions can be compensated using a single collision. -/
theorem fullDominates {good bad : List (RowN N G)}
    (hc : 2≤c) (rect : (r+1)*(c+1)=N+1)
    (all : ∀ a ∈ good, Full c r a d)
    (safe : Safe (good++bad)) (valid : Valid (good++bad) D)
    (root : bases (good++bad)=0) (two : 2≤good.length)
    (dense : (Group.elems (G:=G)).length + 2*bad.length ≤ 2*(c*good.length) ∨
      ((Group.elems (G:=G)).length ≤ 2*(c*good.length) ∧ 4*bad.length ≤ (Group.elems (G:=G)).length)) :
    r*(good++bad).length ≤ 2*D ∧ Generates d ∧ ∀ a ∈ good, Aligned N r d a.f := by
  have ss := safe_head safe
  have span := coverFull all
  have large := Nat.mul_le_mul_left c two
  rw [Nat.mul_comm c 2] at large
  have inj (i j : Nat) (lt : i<j) (le : j≤2*c) : mul d i≠mul d j :=
    injSpan ss span i j lt (by omega)
  have gen := spanCyclic ss span (by omega)
  refine ⟨?_,gen,fun a ha => fullTable hc rect inj (all a ha)⟩
  have nr : r≤N := by rw [Nat.mul_succ] at rect; omega
  have exc : ∃ j u v, Raw bad (mul (-d) j) u v ∧ j≤c*good.length ∧
      v+r*bad.length≤u+(r+1)*j := by
    rcases dense with high|small
    · obtain ⟨j,u,v,bp,bound,amount⟩ := badPath nr (shortWay gen) bad
      exact ⟨j,u,v,bp,by omega,amount⟩
    · obtain ⟨j,u,v,bp,bound,amount⟩ := badShort nr (shortWay gen) bad small.2
      exact ⟨j,u,v,bp,by omega,amount⟩
  obtain ⟨j,u,v,bp,bound,amount⟩ := exc
  obtain ⟨x,y,gp,step⟩ := fullPath hc rect inj all j (by omega)
  have path := rawAppend gp bp
  rw [opposite] at path
  have lim := rawCost valid root path
  rw [List.length_append,Nat.mul_add]
  omega

theorem allClean {l : List (RowN N G)}
    (hc : 2≤c) (rect : (r+1)*(c+1)=N+1)
    (eq : ∀ a∈l, a.r=r ∧ q a=c) :
    ∀ a∈l, Regular a := by
  intro a ha
  obtain ⟨hr,hq⟩ := eq a ha
  apply Dual.regular
  unfold Dual.Clean
  rw [hr,hq]
  have times := Nat.mul_le_mul_left (r+1) hc
  rw [Nat.mul_succ] at rect
  rw [Nat.mul_two] at times
  refine ⟨by omega,Nat.le_antisymm ?_ ?_⟩
  · apply (Nat.le_div_iff_mul_le (by omega)).mpr
    rw [Nat.mul_comm]
    omega
  · apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
    rw [Nat.mul_comm (c+1),Nat.mul_succ]
    omega

#print axioms fullDominates
#print axioms allClean
end Slope
