import ReserveLimit
namespace Slope.Reserve
open UniqueSum UniqueSum.Group
variable {G : Type} [Group G] {d : G} {l g b : List (Row G)} {J : Nat}

/-- Once each individual improvement fits inside an existing run,
    the run grows by the full width of each new row. -/
theorem propagate {N : Nat} {b g : List (RowN N G)} (safe : Safe (b++g)) (form : ∀ a∈g, Straight a d)
    (fit : J≤total q g)
    (caps : ∀ a∈b, ∀ x, B a x → ∃ i, i≤J ∧ x=mul d i) :
    ∃ w, total q (b++g)≤w ∧ Widths d (b++g) w ∧ Span (b++g) d w := by
  induction b with
  | nil =>
    obtain ⟨u,v⟩ := straightSpan form
    exact ⟨_,Nat.le_refl _,v,u⟩
  | cons a b ih =>
    obtain ⟨w,lo,ws,span⟩ := ih (safe_tail (l:=[a]) safe) (fun a h => caps a (by simp [h]))
    have cap (x) (hx : B a x) : ∃ i, i≤w ∧ x=mul d i := by
      obtain ⟨i,h,e⟩ := caps a (by simp) x hx
      rw [addTotal] at lo
      exact ⟨i,by omega,e⟩
    obtain ⟨r,low,c,t⟩ := liftCovered (a:=a) safe span cap
    exact ⟨_,Nat.add_le_add low lo,.cons low c ws,t⟩

theorem expand (safe : Safe l)
    (bound1 : 3*total RowN.r l+14*(Group.elems (G:=G)).length+J≤198*l.length+14 ∨
      14*total RowN.r l+42*(Group.elems (G:=G)).length+3*J≤749*l.length+42)
    (big : 21<J) :
    ∃ g b d, l.Perm (b++g) ∧ (∀ a∈g, Straight a d) ∧ J≤total q g := by
  obtain ⟨u,w,p,reg,pairs,price⟩ := Dual.partition safe
  have first : Dual.Charge 255 3 14 198 (fun j => min 7 j) := by
    set_option maxRecDepth 8192 in unfold Dual.Charge; decide
  have second : Dual.Charge 255 14 42 749 (fun j => min 21 (3*j)) := by
    set_option maxRecDepth 8192 in unfold Dual.Charge; decide
  have costs (r : List (Row G)) :
      total (fun a => min 7 (q a)) r≤7*r.length ∧
      total (fun a => min 7 (q a)) r≤total q r ∧
      total (fun a => min 21 (3*q a)) r≤21*r.length ∧
      total (fun a => min 21 (3*q a)) r≤3*total q r := by
    induction r with
    | nil => simp [total]
    | cons a r ih =>
      simp only [total,List.map_cons,List.sum_cons,List.length_cons] at *
      omega
  have := costs u
  have := price _ _ _ _ first
  have := price _ _ _ _ second
  obtain ⟨d,good⟩ := Dual.common (safe_tail (safe_perm p safe)) (by omega) reg pairs
  exact ⟨u,w,d,p,good,by omega⟩

theorem other (l : List (Row G)) : 52*l.length≤total RowN.r l+3*total q l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have := localPrice a
    change 52*(l.length+1)≤a.r+total RowN.r l+3*(q a+total q l)
    omega

theorem seedLift (safe : Safe l)
    (bound1 : 3*total RowN.r l+14*(Group.elems (G:=G)).length+J≤198*l.length+14 ∨
      14*total RowN.r l+42*(Group.elems (G:=G)).length+3*J≤749*l.length+42)
    (big : 21<J)
    (budget : 5*(Group.elems (G:=G)).length+total RowN.r l+66<66*l.length+5*(J+2) ∨
      3*(Group.elems (G:=G)).length+total RowN.r l+52<52*l.length+3*(J+2))
    (half : (Group.elems (G:=G)).length<2*(total q l+1)) :
    ∃ d w, Generates d ∧ Widths d l w ∧ total q l≤w ∧
      w<(Group.elems (G:=G)).length := by
  obtain ⟨g,b,d,p,forms,fit⟩ := expand safe bound1 big
  have ss := safe_perm p safe
  have caps (a) (ha : a∈b) : ∀ x, B a x → ∃ i, i≤J ∧ x=mul d i := by
    obtain ⟨t,perm⟩ := expose ha
    have pr : l.Perm (t++(a::g)) := p.trans
      ((perm.append_right g).trans (by rw [List.cons_append]; exact List.perm_middle.symm))
    have ok := safe_perm pr safe
    apply compact (safe_tail ok) (straightSpan forms).1 fit
    have size := Nat.le_trans (prepend ok) (bound _)
    have A := bill (t++g)
    have C := other (t++g)
    rw [addTotal,addTotal,List.length_append] at A C
    have z : total RowN.r l=total RowN.r t+(a.r+total RowN.r g) := by
      rw [totalPerm RowN.r pr,addTotal]; rfl
    have len := pr.length_eq
    rw [List.length_append,List.length_cons] at len
    omega
  obtain ⟨w,lo,ws,span⟩ := propagate ss forms fit caps
  rw [←totalPerm q p] at lo
  exact ⟨d,w,spanCyclic ss span (by omega),Dual.widthsPerm p.symm ws,lo,spanBudget ss span⟩

theorem cyclicByte {D : Nat} {e : RegisterLower.Code G} {dec : G → Nat}
    (works : Register.Works 256 255 D e dec)
    (size : ((Group.elems (G:=G)).length≤1911 ∧ D≤3969) ∨
            ((Group.elems (G:=G)).length≤2048 ∧ D≤3763)) : ∃ d : G, Generates d := by
  obtain ⟨l,len,safe,_,r⟩ := fixedWitness works
  have := other l
  have := bill l
  rcases size with small|wide
  · obtain ⟨d,_,gen,_⟩ := seedLift (J:=131) safe (Or.inl (by omega))
      (by decide) (Or.inl (by omega)) (by omega)
    exact ⟨d,gen⟩
  obtain ⟨d,_,gen,_⟩ := seedLift (J:=135) safe (Or.inr (by omega))
    (by decide) (Or.inr (by omega)) (by omega)
  exact ⟨d,gen⟩
#print axioms seedLift
#print axioms cyclicByte
end Slope.Reserve
