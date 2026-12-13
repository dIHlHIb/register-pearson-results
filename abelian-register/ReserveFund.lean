import ReserveFlex

namespace Slope.Reserve
open UniqueSum UniqueSum.Group
variable {G : Type} [Group G]

def rate (j : Nat) := if j=7 then 49 else credit j

set_option maxRecDepth 8192 in
theorem cheapSeven : Dual.Charge 255 21 112 1484 rate := by
  unfold Dual.Charge
  decide

private theorem rates (g : List (Row G)) :
    total (fun a => rate (q a)) g≤total (fun a => credit (q a)) g ∧
    ((∀ a∈g, q a=7) → total (fun a => rate (q a)) g=49*g.length ∧
      total q g=7*g.length) := by
  induction g with
  | nil => simp [total]
  | cons a g ih =>
    constructor
    · change rate (q a)+total (fun a => rate (q a)) g≤credit (q a)+total (fun a => credit (q a)) g
      have : rate (q a)≤credit (q a) := by
        unfold rate
        split
        · rename_i h; rw [h]; decide
        exact Nat.le_refl _
      omega
    intro all
    obtain ⟨u,v⟩ := ih.2 (fun b hb => all b (by simp [hb]))
    change rate (q a)+total (fun a => rate (q a)) g=49*(g.length+1) ∧
      q a+total q g=7*(g.length+1)
    rw [all a (by simp),show rate 7=49 by decide]
    omega

private theorem splitRates {d : G} (l : List (Row G))
    (ok : ∀ a∈l, Regular a ∧ Straight a d) :
    ∃ g b, l.Perm (b++g) ∧ (∀ a∈g, Coin d a) ∧
      total (fun a => rate (q a)) l=total (fun a => rate (q a)) g ∧
      total (fun a => credit (q a)) g=8*(total q g+g.length) := by
  induction l with
  | nil => exact ⟨[],[],by simp,by simp,by simp [total]⟩
  | cons a l ih =>
    obtain ⟨g,b,perm,all,e,z⟩ := ih (fun u hu => ok u (by simp [hu]))
    have ord := perm.cons a
    change ∃ g b, _ ∧ _ ∧ rate (q a)+total (fun a => rate (q a)) l=_ ∧ _
    rw [e]
    by_cases h : 5≤q a ∧ q a≤7
    · refine ⟨a::g,b,ord.trans List.perm_middle.symm,?_,rfl,?_⟩
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hh
        · exact ⟨(ok _ (by simp)).1,(ok _ (by simp)).2,h⟩
        exact all _ hh
      · change credit (q a)+total (fun a => credit (q a)) g = 8*(q a+total q g+(g.length+1))
        rw [credit,if_pos h]
        omega
    · exact ⟨g,a::b,ord,all,by rw [rate,if_neg (by omega : q a≠7),credit,if_neg h,Nat.zero_add],z⟩

theorem gather {l : List (Row G)} {J : Nat} (s : Safe l)
    (sz : 294≤l.length+J)
    (fund : 21*total RowN.r l+112*(Group.elems (G:=G)).length+8*(l.length+J)≤
      1484*l.length+112) :
    ∃ (d : G) (g b : List (Row G)), l.Perm (b++g) ∧ (∀ a∈g, Coin d a) ∧
      Ready g (b.length+J) := by
  obtain ⟨u,w,p,reg,pairs,price⟩ := Dual.partition s
  have bound := price _ _ _ _ cheapSeven
  have small (l : List (Row G)) : total (fun a => rate (q a)) l≤64*l.length := by
    induction l with
    | nil => simp [total]
    | cons a l ih =>
      change rate (q a)+total (fun a => rate (q a)) l≤64*(l.length+1)
      simp only [rate,credit] at *
      split <;> try split
      all_goals omega
  have := small u
  obtain ⟨d,forms⟩ := Dual.common (safe_tail (safe_perm p s)) (by omega) reg pairs
  obtain ⟨g,b,perm,coins,rt,budget⟩ := splitRates (d:=d) u (fun a h => ⟨reg a h,forms a h⟩)
  have hh : l.Perm (w++b++g) := (p.trans (perm.append_left w)).trans (by rw [List.append_assoc])
  have len := hh.length_eq
  rw [List.length_append] at len
  have size := coinSize coins
  have r := (rates g).1
  refine ⟨d,g,w++b,hh,coins,by omega,by omega,?_⟩
  by_cases big : b.length+(w.length+J)+84≤total q g
  · left; rw [List.length_append]; omega
  right
  refine ⟨by omega,?_⟩
  apply Classical.byContradiction
  intro no
  have only (a) (ha : a∈g) : q a=7 := by
    have := (coins a ha).2.2
    have h : ¬q a≤6 := fun le => no ⟨a,ha,le⟩
    omega
  have := (rates g).2 only
  rw [List.length_append] at len
  omega
#print axioms gather
end Slope.Reserve
