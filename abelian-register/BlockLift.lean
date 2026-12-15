import SlopeGrid

/-! An inverse theorem for sums chosen from ordered rows. The size
    hypothesis concerns the sumset, independently of the group order. -/
namespace Slope.Blocks
open UniqueSum UniqueSum.Group Reserve
variable {N m : Nat} {G : Type} [Group G] {d : G} {l : List (RowN N G)}

def Eligible (m : Nat) (l : List (RowN N G)) :=
  ∀ a∈l, m≤q a ∧ (q a=m → Regular a)

theorem floorSize (eligible : Eligible m l) : m*l.length≤total q l := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    have := (eligible a (by simp)).1
    have := ih (fun a h => eligible a (by simp [h]))
    change m*(l.length+1)≤q a+total q l
    rw [Nat.mul_succ]
    omega

private theorem pack (n : Nat) (l : List (RowN N G)) (len : l.length=n)
    (h : Safe l) (elig : Eligible m l) :
    ∃ g b, l.Perm (g++b) ∧ (∀ a∈g, Regular a) ∧
      (∀ a b rest, g.Perm (a::b::rest) → Pair a b) ∧
      (m+1)*l.length+1≤card (Reach l)+g.length := by
  induction n using Nat.strongRecOn generalizing l with
  | ind n ih =>
    by_cases solo : ∃ a t, l.Perm (a::t) ∧ m<q a
    · obtain ⟨a,t,p,out⟩ := solo
      have plen := p.length_eq
      have safe := safe_perm p h
      obtain ⟨g,b,arr,clean,ok,bill⟩ := ih t.length (by simp at plen; omega) t rfl
        (safe_tail (l:=[a]) safe) (fun u m => elig u (p.mem_iff.mpr (by simp [m])))
      refine ⟨g,a::b,p.trans (List.perm_cons_append_cons a arr),clean,ok,?_⟩
      rw [plen,cardPerm p,List.length_cons,Nat.mul_succ]
      have rise := oneGrow safe
      omega
    have all (a : RowN N G) (ha : a∈l) : Regular a := by
      obtain ⟨t,p⟩ := expose ha
      have up : ¬m<q a := fun z => solo ⟨a,t,p,z⟩
      have := elig a ha
      exact this.2 (by omega)
    by_cases duo : ∃ a b t, l.Perm (a::b::t) ∧ ¬Pair a b
    · obtain ⟨a,b,t,p,out⟩ := duo
      have plen := p.length_eq
      have safe := safe_perm p h
      obtain ⟨g,s,arr,clean,ok,bill⟩ := ih t.length (by simp at plen; omega) t rfl
        (safe_tail (l:=[a,b]) safe) (fun u m => elig u (p.mem_iff.mpr (by simp [m])))
      refine ⟨g,a::b::s,p.trans (List.perm_cons_append_cons a
        (List.perm_cons_append_cons b arr)),clean,ok,?_⟩
      have ha : a∈l := p.mem_iff.mpr (by simp)
      have hb : b∈l := p.mem_iff.mpr (by simp)
      have := Grid.rise (all a ha) (all b hb) safe out
      have := (elig a ha).1
      have := (elig b hb).1
      rw [plen,cardPerm p,List.length_cons,List.length_cons,Nat.mul_succ,Nat.mul_succ]
      omega
    refine ⟨l,[],by simp,all,fun a b t p =>
      Classical.byContradiction (fun out => duo ⟨a,b,t,p,out⟩),?_⟩
    have := floorSize elig
    have := baseGrow h
    rw [Nat.succ_mul]
    omega

private def Seed (l : List (RowN N G)) (k : Nat) :=
  ∃ (b g : List (RowN N G)) (d : G), l.Perm (b++g) ∧ (∀ a∈g, Straight a d) ∧ g.length=k

private theorem maximal (s : Safe l) (elig : Eligible m l)
    (few : card (Reach l)<(m+1)*l.length) :
    ∃ k, Seed l k ∧ 2≤k ∧ ∀ j, Seed l j → j≤k := by
  obtain ⟨u,w,p,reg,pairs,cost⟩ := pack _ _ rfl s elig
  obtain ⟨d,f⟩ := Dual.common (safe_head (safe_perm p s)) (by omega) reg pairs
  have sub (j) (h : Seed l j) : j≤l.length := by
    obtain ⟨b,g,_,pm,_,rfl⟩ := h
    rw [pm.length_eq,List.length_append]
    omega
  have start : Seed l u.length := ⟨w,u,d,p.trans List.perm_append_comm,f,rfl⟩
  obtain ⟨v,⟨k,hk,hv⟩,least⟩ := RegisterLower.least (fun v => ∃ k, Seed l k ∧ k+v=l.length)
    (l.length-u.length) ⟨_,start,by have := sub _ start; omega⟩
  have best (j) (h : Seed l j) : j≤k := by
    have := sub _ h
    have := least (l.length-j) ⟨_,h,by omega⟩
    omega
  have := best _ start
  exact ⟨k,hk,by omega,best⟩

theorem rectify (s : Safe l) (elig : Eligible m l) (lo : 3≤m)
    (few : card (Reach l)<(m+1)*l.length) :
    ∃ d w, Widths d l w ∧ Span l d w := by
  obtain ⟨k,⟨b,g,d,p,form,rfl⟩,long,best⟩ := maximal s elig few
  have ss := safe_perm p s
  have len := floorSize (m:=m) (l:=g) (fun a h => elig a (p.mem_iff.mpr (List.mem_append_right _ h)))
  have caps (a) (ha : a∈b) : ∀ x, B a x → ∃ i, i≤total q g ∧ x=mul d i := by
    obtain ⟨t,perm⟩ := expose ha
    have pr : l.Perm (t++(a::g)) := p.trans
      ((perm.append_right g).trans (by rw [List.cons_append]; exact List.perm_middle.symm))
    have ok := safe_perm pr s
    apply compact (safe_tail ok) (straightSpan form).1 (Nat.le_refl _)
    have st := safe_head ok
    obtain ⟨u,v,ar,reg,pairs,price⟩ := pack _ _ rfl st
      (m:=m) (fun x h => elig x (pr.mem_iff.mpr (List.mem_append_left _ h)))
    have small : u.length≤g.length := by
      by_cases big : 2≤u.length
      · obtain ⟨e,f⟩ := Dual.common (safe_head (safe_perm ar st)) big reg pairs
        apply best
        refine ⟨(a::g)++v,u,e,?_,f,rfl⟩
        rw [List.append_assoc]
        exact pr.trans (List.perm_append_comm.trans ((ar.trans List.perm_append_comm).append_left _))
      omega
    have branch := grow ok
    rw [←cardPerm pr] at branch
    have size := few
    rw [pr.length_eq,List.length_append,List.length_cons,Nat.mul_add,Nat.mul_succ,
      Nat.succ_mul m g.length] at size
    have prod := Nat.mul_le_mul_right (g.length-1) lo
    rw [Nat.mul_sub m,Nat.mul_one] at prod
    have := Nat.mul_le_mul_left m long
    omega
  obtain ⟨w,_,ws,span⟩ := propagate ss form (Nat.le_refl _) caps
  refine ⟨d,w,Dual.widthsPerm p.symm ws,?_⟩
  intro i hi
  obtain ⟨k,t,z⟩ := span i hi
  exact ⟨k,trailPerm p.symm t,z⟩

#print axioms rectify
end Slope.Blocks
