import PlateauCore
import SlopeRescue

namespace Slope
open UniqueSum UniqueSum.Group
variable {N c r : Nat} {G : Type} [Group G] {d : G}

/-- The upper input can stay at the last point of the first cell in
    every row, while the lower inputs are cell origins. -/
private theorem reverseGrid {good : List (RowN N G)}
    (hc : 2≤c) (rect : (r+1)*(c+1)=N+1)
    (inj : ∀ i j, i<j → j≤2*c → mul d i≠mul d j)
    (all : ∀ a∈good, Full c r a d) (k : Nat) (hk : k≤c*good.length) :
    Path good (mul (-d) k) (r*good.length) ((r+1)*k) := by
  induction good generalizing k with
  | nil =>
    have eq : k=0 := by simpa using hk
    subst k
    simpa [mul] using (Path.nil (N:=N) (G:=G))
  | cons a good ih =>
    let j := min c k
    have jc : j≤c := Nat.min_le_left _ _
    have jk : j≤k := Nat.min_le_right _ _
    have budget : k-j≤c*good.length := by
      simp only [List.length_cons,Nat.mul_succ] at hk
      unfold j
      omega
    have tail := ih (fun b hb => all b (by simp [hb])) (k-j) budget
    have ha := all a (by simp)
    have endp : (r+1)*c+r=N := by rw [Nat.mul_succ] at rect; omega
    have bound := Nat.mul_le_mul_left (r+1) jc
    have first := fullTable hc rect inj ha r (by omega)
    rw [Nat.div_eq_of_lt (Nat.lt_succ_self r),mul,zero_add] at first
    have next := fullTable hc rect inj ha ((r+1)*j) (by omega)
    rw [Nat.mul_div_cancel_left j (Nat.zero_lt_succ _)] at next
    have cancel : mul (-d) j+mul d j=0 := by rw [add_comm,opposite]
    have step : Step a (mul (-d) j) r ((r+1)*j) := by
      refine ⟨by omega,by omega,?_⟩
      rw [ha.2.2.1.1,zero_add,next,←add_assoc,cancel,zero_add,first]
    have walk := Path.cons step tail
    rw [←mul_add,Nat.add_sub_of_le jk,←Nat.mul_add,Nat.add_sub_of_le jk] at walk
    simpa only [List.length_cons,Nat.mul_succ,Nat.add_comm r (r*good.length)] using walk

theorem backFull {good : List (RowN N G)}
    (hc : 2≤c) (rect : (r+1)*(c+1)=N+1)
    (inj : ∀ i j, i<j → j≤2*c → mul d i≠mul d j)
    (all : ∀ a∈good, Full c r a d) (k : Nat) (hk : k≤c*good.length) :
    ∃ u v, Path good (mul (-d) k) u v ∧ u+(r+1)*k=v+r*good.length :=
  ⟨_,_,reverseGrid hc rect inj all k hk,Nat.add_comm _ _⟩

private theorem widthBound {good : List (RowN N G)} {w : Nat}
    (h : Widths d good w) : total q good≤w := by
  induction h with
  | nil => exact Nat.le_refl 0
  | cons low _ _ ih => exact Nat.add_le_add low ih

theorem frontBad {w : Nat} {bad good : List (RowN N G)} (widths : Widths d (bad++good) w) :
    ∃ j u v, Path bad (mul d j) u v ∧ u=v+N*bad.length ∧ j+total q good≤w := by
  induction bad generalizing w with
  | nil => exact ⟨0,0,0,.nil,by simp,by simpa using widthBound widths⟩
  | cons a bad ih =>
    cases widths with
    | cons low cap more =>
      obtain ⟨j,u,v,tail,dist,charge⟩ := ih more
      obtain ⟨i,le,s⟩ := fullStep a d _ cap
      have walk := Path.cons s tail
      rw [←mul_add] at walk
      refine ⟨i+j,_,_,walk,?_,by omega⟩
      rw [List.length_cons,Nat.mul_succ]
      omega

theorem pathsJoin {a b : List (RowN N G)} {g h : G} {p q x y : Nat}
    (left : Path a g p q) (right : Path b h x y) :
    Path (a++b) (g+h) (p+x) (q+y) := by
  induction left with
  | nil => simpa only [List.nil_append,zero_add,Nat.zero_add] using right
  | cons step _ ih =>
    simpa only [List.cons_append,add_assoc,Nat.add_assoc] using Path.cons step ih

#print axioms backFull
#print axioms frontBad
#print axioms pathsJoin
end Slope
