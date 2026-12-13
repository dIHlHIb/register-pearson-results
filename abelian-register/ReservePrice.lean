import PlateauCore
import SlopeCover

/-! Retain every regular row of width five through seven. These rows
    can pay for a displacement using endpoints even if the inputs
    are not split into equal cells. -/
namespace Slope.Reserve
open UniqueSum UniqueSum.Group
variable {G : Type} [Group G]

def credit (q : Nat) := if 5≤q ∧ q≤7 then 8*(q+1) else 0

set_option maxRecDepth 8192 in
theorem tariff : Dual.Charge 255 21 112 1484 credit := by
  unfold Dual.Charge
  decide

theorem rent (a : Row G) : 66 ≤ a.r+5*q a := by
  have h : ∀ i : Fin 256, 66≤i.val+5*(255/(i.val+1)) := by
    set_option maxRecDepth 8192 in decide
  have := a.fit
  have := a.len
  have s : 66≤a.r+5*(255/(a.r+1)) := h ⟨a.r,by omega⟩
  have := basicLevels a
  omega

theorem bill (l : List (Row G)) : 66*l.length≤total RowN.r l+5*total q l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have := rent a
    change 66*(l.length+1)≤a.r+total RowN.r l+5*(q a+total q l)
    omega

def Coin (d : G) (a : Row G) := Regular a ∧ Straight a d ∧ 5≤q a ∧ q a≤7

private theorem splitCoins {d : G} (l : List (Row G))
    (ok : ∀ a∈l, Regular a ∧ Straight a d) :
    ∃ g b, l.Perm (b++g) ∧ (∀ a∈g, Coin d a) ∧
      total (fun a => credit (q a)) l=8*(total q g+g.length) := by
  induction l with
  | nil => exact ⟨[],[],by simp,by simp,by simp [total]⟩
  | cons a l ih =>
    obtain ⟨g,b,perm,all,z⟩ := ih (fun u hu => ok u (by simp [hu]))
    have ord := perm.cons a
    change ∃ g b, _ ∧ _ ∧ credit (q a)+total (fun a => credit (q a)) l=8*(total q g+List.length g)
    rw [z]
    by_cases h : 5≤q a ∧ q a≤7
    · refine ⟨a::g,b,ord.trans List.perm_middle.symm,?_,?_⟩
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hh
        · exact ⟨(ok _ (by simp)).1,(ok _ (by simp)).2,h⟩
        exact all _ hh
      · change credit (q a)+_ = 8*(q a+total q g+(g.length+1))
        rw [credit,if_pos h]
        omega
    · exact ⟨g,a::b,ord,all,by rw [credit,if_neg h,Nat.zero_add]⟩

theorem extract {l : List (Row G)} (s : Safe l)
    (pay : 21*total RowN.r l+112*(Group.elems (G:=G)).length+65≤1484*l.length+112) :
    ∃ (d : G) (g b : List (Row G)), l.Perm (b++g) ∧ (∀ a∈g, Coin d a) ∧
      1484*l.length+112≤21*total RowN.r l+112*(Group.elems (G:=G)).length+
        8*(total q g+g.length) := by
  obtain ⟨u,w,p,reg,pairs,price⟩ := Dual.partition s
  have bound := price _ _ _ _ tariff
  have maxPay (k : List (Row G)) : total (fun a => credit (q a)) k≤64*k.length := by
    induction k with
    | nil => simp [total]
    | cons a k ih =>
      change credit (q a)+total (fun a => credit (q a)) k≤64*(k.length+1)
      unfold credit at *
      split <;> omega
  have len := maxPay u
  obtain ⟨d,forms⟩ := Dual.common (safe_tail (safe_perm p s)) (by omega) reg pairs
  obtain ⟨g,b,perm,coins,budget⟩ := splitCoins (d:=d) u (fun a h => ⟨reg a h,forms a h⟩)
  rw [budget] at bound
  exact ⟨d,g,w++b,(p.trans (perm.append_left w)).trans (by rw [List.append_assoc]),coins,bound⟩

theorem coinSize {d : G} {g : List (Row G)} (all : ∀ a∈g, Coin d a) :
    5*g.length≤total q g ∧ total q g≤7*g.length := by
  induction g with
  | nil => simp [total]
  | cons a g ih =>
    have := ih (fun u h => all u (by simp [h]))
    have := (all a (by simp)).2.2
    change 5*(g.length+1)≤q a+total q g ∧ q a+total q g≤7*(g.length+1)
    omega

#print axioms tariff
#print axioms extract
end Slope.Reserve
