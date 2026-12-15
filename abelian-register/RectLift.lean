import BlockLift
import GridRows

/-! The alphabet contains s(s+1) integers. Both neighboring scalar
    partitions fill it exactly. -/
namespace Slope.Rectangle
open UniqueSum UniqueSum.Group Reserve Grid
open RegisterLower (rightZero cancel)
variable {N s t D M : Nat} {G : Type} [Group G] {d : G}
    {a : RowN N G} {l c f h g b e : List (RowN N G)}

private theorem balance {x y : Nat} (p : s*(s+1)≤x*y) (small : x+y≤2*s+1) (le : x≤y)
    (pos : 0<s) : x=s ∧ y=s+1 := by
  have xs : x≤s := by omega
  have b := Nat.mul_le_mul_left x (show y≤s+1+(s-x) by omega)
  rw [Nat.mul_add] at b
  have c := Nat.mul_le_mul_right (s-x) xs
  rw [Nat.mul_sub s,Nat.mul_comm s x] at c
  have := Nat.mul_le_mul_right s xs
  rw [Nat.mul_succ] at b
  have p0 := p
  rw [Nat.mul_succ] at p0
  have eq : x=s := by omega
  subst x
  exact ⟨rfl,Nat.le_antisymm (by omega) (Nat.le_of_mul_le_mul_left p pos)⟩

theorem tariff (rect : N+1=s*(s+1)) (large : 4≤s) (r q : Nat) (floor : N/(r+1)≤q) :
    2*s≤r+q+1 ∧ (r+q<2*s → (r=s ∧ q+1=s) ∨ (r+1=s ∧ q=s)) := by
  have p : s*(s+1)≤(r+1)*(q+1) := by
    rw [←rect,Nat.mul_comm]
    have : N<(q+1)*(r+1) := (Nat.div_lt_iff_lt_mul (by omega)).mp (by omega : N/(r+1)<q+1)
    omega
  by_cases low : r+q<2*s
  · rcases Nat.le_total (r+1) (q+1) with le|le
    · have := balance p (by omega) le (by omega)
      omega
    rw [Nat.mul_comm (r+1)] at p
    have := balance p (by omega) le (by omega)
    omega
  omega

theorem tight (rect : N+1=s*(s+1)) (large : 4≤s) (a : RowN N G) (cheap : a.r+q a<2*s) :
    Regular a ∧ s≤q a+1 := by
  have v := basicLevels a
  have := tariff rect large _ _ v
  have := tariff rect large a.r _ (Nat.le_refl _)
  have size : 2≤q a := by omega
  have sat : q a=N/(a.r+1) := by omega
  exact ⟨⟨peakAll size sat,sat,size⟩,by omega⟩

theorem bulk (rect : N+1=s*(s+1)) (large : 4≤s) (l : List (RowN N G)) :
    2*s*l.length≤total RowN.r l+total q l+l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have := (tariff rect large _ _ (basicLevels a)).1
    change 2*s*(l.length+1)≤a.r+total RowN.r l+(q a+total q l)+(l.length+1)
    rw [Nat.mul_succ]
    omega

private theorem pack (rect : N+1=s*(s+1)) (large : 4≤s)
    (n : Nat) (l : List (RowN N G)) (len : l.length=n) (h : Safe l) :
    ∃ g b, l.Perm (g++b) ∧ (∀ a∈g, Regular a ∧ s≤q a+1) ∧
      (∀ a b rest, g.Perm (a::b::rest) → Pair a b) ∧
      2*s*l.length+1≤total RowN.r l+card (Reach l)+g.length := by
  induction n using Nat.strongRecOn generalizing l with
  | ind n ih =>
    by_cases solo : ∃ a t, l.Perm (a::t) ∧ 2*s≤a.r+q a
    · obtain ⟨a,t,p,out⟩ := solo
      have plen := p.length_eq
      have safe := safe_perm p h
      obtain ⟨g,b,arr,clean,ok,bill⟩ := ih t.length (by simp at plen; omega) t rfl
        (safe_tail (l:=[a]) safe)
      refine ⟨g,a::b,p.trans (List.perm_cons_append_cons a arr),clean,ok,?_⟩
      rw [plen,cardPerm p,totalPerm RowN.r p,List.length_cons,Nat.mul_succ]
      have rise := oneGrow safe
      change _≤a.r+total RowN.r t+_+_
      omega
    have all (a : RowN N G) (ha : a∈l) : Regular a ∧ s≤q a+1 := by
      obtain ⟨t,p⟩ := expose ha
      exact tight rect large a (Nat.lt_of_not_ge (fun z => solo ⟨a,t,p,z⟩))
    by_cases duo : ∃ a b t, l.Perm (a::b::t) ∧ ¬Pair a b
    · obtain ⟨a,b,t,p,out⟩ := duo
      have plen := p.length_eq
      have safe := safe_perm p h
      obtain ⟨g,b',arr,clean,ok,bill⟩ := ih t.length (by simp at plen; omega) t rfl
        (safe_tail (l:=[a,b]) safe)
      refine ⟨g,a::b::b',p.trans (List.perm_cons_append_cons a
        (List.perm_cons_append_cons b arr)),clean,ok,?_⟩
      have ha := all a (p.mem_iff.mpr (by simp))
      have hb := all b (p.mem_iff.mpr (by simp))
      have := Grid.rise ha.1 hb.1 safe out
      have := (tariff rect large _ _ (basicLevels a)).1
      have := (tariff rect large _ _ (basicLevels b)).1
      rw [plen,cardPerm p,totalPerm RowN.r p,List.length_cons,List.length_cons,Nat.mul_succ,Nat.mul_succ]
      change _≤a.r+(b.r+total RowN.r t)+_+_
      omega
    refine ⟨l,[],by simp,all,fun a b t p =>
      Classical.byContradiction (fun out => duo ⟨a,b,t,p,out⟩),?_⟩
    have := bulk rect large l
    have := baseGrow h
    omega
private def Seed (s : Nat) (l : List (RowN N G)) (k : Nat) :=
  ∃ (b g : List (RowN N G)) (d : G), l.Perm (b++g) ∧ (∀ a∈g, Straight a d ∧ s≤q a+1) ∧ g.length=k

private theorem maximal (rect : N+1=s*(s+1)) (large : 4≤s) (safe : Safe l)
    (few : total RowN.r l+card (Reach l)+4≤2*s*l.length) :
    ∃ k, Seed s l k ∧ 5≤k ∧ ∀ j, Seed s l j → j≤k := by
  obtain ⟨u,w,p,reg,pairs,cost⟩ := pack rect large _ _ rfl safe
  obtain ⟨d,f⟩ := Dual.common (safe_head (safe_perm p safe)) (by omega) (fun a m => (reg a m).1) pairs
  have sub (j) (h : Seed s l j) : j≤l.length := by
    obtain ⟨b,g,_,pm,_,rfl⟩ := h
    rw [pm.length_eq,List.length_append]
    omega
  have start : Seed s l u.length := ⟨w,u,d,p.trans List.perm_append_comm,fun a m => ⟨f a m,(reg a m).2⟩,rfl⟩
  obtain ⟨v,⟨k,hk,hv⟩,least⟩ := RegisterLower.least (fun v => ∃ k, Seed s l k ∧ k+v=l.length)
    (l.length-u.length) ⟨_,start,by have := sub _ start; omega⟩
  have best (j) (h : Seed s l j) : j≤k := by
    have := sub _ h
    have := least (l.length-j) ⟨_,h,by omega⟩
    omega
  have := best _ start
  exact ⟨k,hk,by omega,best⟩

theorem rectify (rect : N+1=s*(s+1)) (large : 4≤s) (safe : Safe l)
    (few : total RowN.r l+card (Reach l)+4≤2*s*l.length) :
    ∃ d w, Widths d l w ∧ Span l d w := by
  obtain ⟨k,⟨b,g,d,p,rows,rfl⟩,long,best⟩ := maximal rect large safe few
  have form (a) (h : a∈g) := (rows a h).1
  have ss := safe_perm p safe
  have len : s*g.length≤total q g+g.length := by
    suffices ∀ u : List (RowN N G), (∀ a∈u, s≤q a+1) → s*u.length≤total q u+u.length from
      this g (fun a h => (rows a h).2)
    intro u
    induction u with
    | nil => simp
    | cons a u ih =>
      intro h
      have := ih (fun x m => h x (by simp [m]))
      have := h a (by simp)
      change s*(u.length+1)≤q a+total q u+(u.length+1)
      rw [Nat.mul_succ]
      omega
  have caps (a) (ha : a∈b) : ∀ x, B a x → ∃ i, i≤total q g ∧ x=mul d i := by
    obtain ⟨t,perm⟩ := expose ha
    have pr : l.Perm (t++(a::g)) := p.trans
      ((perm.append_right g).trans (by rw [List.cons_append]; exact List.perm_middle.symm))
    have ok := safe_perm pr safe
    apply compact (safe_tail ok) (straightSpan form).1 (Nat.le_refl _)
    have st := safe_head ok
    obtain ⟨u,v,ar,reg,pairs,price⟩ := pack rect large _ _ rfl st
    have small : u.length≤g.length := by
      by_cases big : 2≤u.length
      · obtain ⟨e,f⟩ := Dual.common (safe_head (safe_perm ar st)) big (fun a m => (reg a m).1) pairs
        apply best
        refine ⟨(a::g)++v,u,e,?_,fun a m => ⟨f a m,(reg a m).2⟩,rfl⟩
        rw [List.append_assoc]
        exact pr.trans (List.perm_append_comm.trans ((ar.trans List.perm_append_comm).append_left _))
      omega
    have branch := grow ok
    rw [←cardPerm pr] at branch
    have size := few
    rw [pr.length_eq,List.length_append,List.length_cons,Nat.mul_add,Nat.mul_succ,
      totalPerm RowN.r pr,addTotal] at size
    have ra : total RowN.r (a::g)=a.r+total RowN.r g := rfl
    have prod := Nat.mul_le_mul_right (g.length-2) large
    rw [Nat.mul_sub s,Nat.mul_two] at prod
    have := Nat.mul_le_mul_left s long
    have := bulk rect large g
    rw [Nat.mul_assoc 2 s g.length] at this size
    omega
  obtain ⟨w,_,ws,span⟩ := propagate ss form (Nat.le_refl _) caps
  refine ⟨d,w,Dual.widthsPerm p.symm ws,?_⟩
  intro i hi
  obtain ⟨k,t,z⟩ := span i hi
  exact ⟨k,trailPerm p.symm t,z⟩

#print axioms rectify
end Slope.Rectangle
