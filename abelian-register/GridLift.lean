import SlopeGrid

/-! Extract the largest compatible progression. When a row is too wide to
    append, apply the same packing inequality to the untouched rows. -/
namespace Slope.Grid
open UniqueSum UniqueSum.Group Dual Reserve
variable {G : Type} [Group G] {l : List (Row G)}

noncomputable def rebate (a : Row G) := min 21 (3*q a)

private theorem soloPrice (a : Row G) (out : ¬Clean a) : 55≤a.r+3*q a := by
  have := basicLevels a
  have price : ∀ i : Fin 256, 52≤i.val+3*(255/(i.val+1)) := by
    set_option maxRecDepth 8192 in decide
  have r : 52≤a.r+3*(255/(a.r+1)) := price ⟨a.r,by have := a.fit; have := a.len; omega⟩
  unfold Clean at out
  omega

theorem prices (l : List (Row G)) : 385*l.length≤7*total RowN.r l+21*total q l+total rebate l ∧
    total rebate l≤21*l.length ∧ total rebate l≤3*total q l := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    have tab : ∀ i : Fin 256, let j := 255/(i.val+1)
                  385≤7*i.val+21*j+min 21 (3*j) := by
      set_option maxRecDepth 8192 in decide
    have h := tab ⟨a.r,by have := a.fit; have := a.len; omega⟩
    dsimp only at h
    have := basicLevels a
    simp only [total,List.length_cons,List.map_cons,List.sum_cons,rebate] at ih ⊢
    omega

private theorem pack (n : Nat) (l : List (Row G)) (len : l.length=n) (h : Safe l) :
    ∃ good bad : List (Row G), l.Perm (good++bad) ∧ (∀ a ∈ good, Clean a) ∧
      (∀ a b rest, good.Perm (a::b::rest) → Pair a b) ∧
      385*l.length+21 ≤ 7*total RowN.r l + 21*card (Reach l) + total rebate good := by
  classical
  induction n using Nat.strongRecOn generalizing l with
  | ind n ih =>
    by_cases solo : ∃ a t, l.Perm (a::t) ∧ ¬Clean a
    · obtain ⟨a,t,p,out⟩ := solo
      have plen := p.length_eq
      have safe := safe_perm p h
      obtain ⟨g,b,arr,clean,ok,bill⟩ := ih t.length (by simp at plen; omega) t rfl
        (safe_tail (l:=[a]) safe)
      refine ⟨g,a::b,p.trans (List.perm_cons_append_cons a arr),clean,ok,?_⟩

      rw [plen,totalPerm RowN.r p,cardPerm p]
      have rise := oneGrow safe
      have cost := soloPrice a out
      change 385*(t.length+1)+21 ≤ 7*(a.r+total RowN.r t) + 21*card (Reach (a::t)) + _
      omega
    · by_cases duo : ∃ a b t, l.Perm (a::b::t) ∧ ¬Pair a b
      · obtain ⟨a,b,t,p,out⟩ := duo
        have plen := p.length_eq
        have safe := safe_perm p h
        obtain ⟨g,s,arr,clean,ok,bill⟩ := ih t.length (by simp at plen; omega) t rfl
          (safe_tail (l:=[a,b]) safe)
        refine ⟨g,a::b::s,p.trans (List.perm_cons_append_cons a
          (List.perm_cons_append_cons b arr)),clean,ok,?_⟩

        rw [plen,totalPerm RowN.r p,cardPerm p]
        have ha : Clean a := Classical.byContradiction (fun h => solo ⟨a,_,p,h⟩)
        have hb : Clean b := Classical.byContradiction
          (fun h => solo ⟨b,_,p.trans (.swap _ _ _),h⟩)
        have rise := Grid.rise (regular ha) (regular hb) safe out
        have := localPrice a
        have := localPrice b
        change 385*(t.length+1+1)+21 ≤ 7*(a.r+(b.r+total RowN.r t)) +
          21*card (Reach (a::b::t)) + _
        omega
      · have all (a : Row G) (ha : a ∈ l) : Clean a := by
          obtain ⟨t,p⟩ := expose ha
          exact Classical.byContradiction (fun out => solo ⟨a,t,p,out⟩)
        refine ⟨l,[],by simp,all,fun a b t p =>
          Classical.byContradiction (fun out => duo ⟨a,b,t,p,out⟩),?_⟩

        have := prices l
        have := baseGrow h
        omega

def Seed (l : List (Row G)) (k : Nat) :=
  ∃ (b g : List (Row G)) (d : G), l.Perm (b++g) ∧ (∀ a∈g, Straight a d) ∧ total q g=k

private theorem claim (s : Safe l) {k : Nat} (lo : 7≤k) (maximal : ∀ j, Seed l j → j≤k) :
    385*l.length+21≤7*total RowN.r l+21*card (Reach l)+3*k := by
  obtain ⟨u,b,p,clean,pairs,price⟩ := pack _ _ rfl s
  have := prices u
  by_cases big : 2≤u.length
  · obtain ⟨d,h⟩ := common (safe_head (safe_perm p s)) big (fun a ha => regular (clean a ha)) pairs
    have := maximal _ ⟨b,u,d,p.trans List.perm_append_comm,h,rfl⟩
    omega
  omega

private theorem biggest (s : Safe l)
    (cost : total RowN.r l+3*(Group.elems (G:=G)).length+6≤55*l.length) :
    ∃ k, Seed l k ∧ 21≤k ∧ ∀ j, Seed l j → j≤k := by
  let m := (Group.elems (G:=G)).length
  have fits (j) (h : Seed l j) : j<m := by
    obtain ⟨u,g,d,p,_,rfl⟩ := h
    have h := baseGrow (safe_perm p s)
    have := bound (Reach (u++g))
    rw [addTotal] at h
    unfold m
    omega
  obtain ⟨u,b,p,clean,pairs,price⟩ := pack _ _ rfl s
  have := prices u
  have := bound (Reach l)
  obtain ⟨d,h⟩ := common (safe_head (safe_perm p s)) (by omega) (fun a ha => regular (clean a ha)) pairs
  have start : Seed l (total q u) := ⟨b,u,d,p.trans List.perm_append_comm,h,rfl⟩
  obtain ⟨v,⟨k,hk,hv⟩,least⟩ := RegisterLower.least (fun v => ∃ k, Seed l k ∧ k+v=m)
    (m-total q u) ⟨_,start,by have := fits _ start; omega⟩
  have best (j) (h : Seed l j) : j≤k := by
    have := fits _ h
    have := least (m-j) ⟨_,h,by omega⟩
    omega
  have := best _ start
  exact ⟨k,hk,by omega,best⟩

theorem lift (s : Safe l)
    (cost : total RowN.r l+3*(Group.elems (G:=G)).length+6≤55*l.length) :
    ∃ d w, Widths d l w ∧ total q l≤w ∧ w<(Group.elems (G:=G)).length ∧
      Span l d w := by
  obtain ⟨k,⟨b,g,d,p,form,rfl⟩,lo,best⟩ := biggest s cost
  have ss := safe_perm p s
  have caps (a) (ha : a∈b) : ∀ x, B a x → ∃ i, i≤total q g ∧ x=mul d i := by
    obtain ⟨t,perm⟩ := expose ha
    have pr : l.Perm (t++(a::g)) := p.trans
      ((perm.append_right g).trans (by rw [List.cons_append]; exact List.perm_middle.symm))
    have ok := safe_perm pr s
    apply compact (safe_tail ok) (straightSpan form).1 (Nat.le_refl _)
    have maxT (j) (h : Seed t j) : j≤total q g := by
      obtain ⟨u,v,e,ar,f,eq⟩ := h
      apply best
      refine ⟨(a::g)++u,v,e,?_,f,eq⟩
      rw [List.append_assoc]
      exact pr.trans (List.perm_append_comm.trans (ar.append_left _))
    have rest := claim (safe_head ok) (by omega) maxT
    have branch := grow ok
    rw [←cardPerm pr] at branch
    have size := bound (Reach l)
    have pay := prices g
    have z : total RowN.r l=total RowN.r t+(a.r+total RowN.r g) := by
      rw [totalPerm RowN.r pr,addTotal]; rfl
    have len := pr.length_eq
    rw [List.length_append,List.length_cons] at len
    omega
  obtain ⟨w,low,ws,span⟩ := propagate ss form (Nat.le_refl _) caps
  rw [←totalPerm q p] at low
  refine ⟨d,w,widthsPerm p.symm ws,low,spanBudget ss span,?_⟩
  intro i hi
  obtain ⟨k,t,z⟩ := span i hi
  exact ⟨k,trailPerm p.symm t,z⟩

theorem cyclic {t D : Nat} {e : RegisterLower.Code G} {dec : G → Nat}
    (works : Register.Works t 255 D e dec)
    (size : 2*D+3*(Group.elems (G:=G)).length+6≤55*t)
    (half : 4*D+3*(Group.elems (G:=G)).length<104*t+6) :
    ∃ d : G, Generates d := by
  obtain ⟨l,len,safe,_,r⟩ := fixedWitness works
  obtain ⟨d,w,ws,lo,_,inj⟩ := lift safe (by omega)
  have := other l
  exact ⟨d,spanCyclic safe inj (by omega)⟩

#print axioms lift
#print axioms cyclic
end Slope.Grid
