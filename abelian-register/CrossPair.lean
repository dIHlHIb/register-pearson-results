import CrossSplit
namespace Slope.Grid
open UniqueSum UniqueSum.Group Reserve
open RegisterLower (rightZero cancel)
variable {G : Type} [Group G] {d : G} {a c : Row G} {l b g r t s : List (Row G)}
  {i j k n m u v x y p w D : Nat}
variable {f : Nat → Nat}

theorem sizesAtCross (inj : Long d) (bd : ∀ a∈(l++g)++b, Bounded d a)
    (low : ∀ a∈l, Low d a) (high : ∀ a∈g, High d a)
    (rest : ∀ a∈b, ¬Low d a ∧ ¬High d a) (order : l.length≤g.length)
    (valid : Valid ((l++g)++b) D) (len : ((l++g)++b).length=8*k)
    (bill : 2*D=248*k) (cap : total (width d) ((l++g)++b)≤63*k) :
    b=[] ∧ l.length=k ∧ g.length=7*k ∧ total (width d) g=8*g.length ∧
      Path l (mul d (7*k)) (255*l.length) 0 := by
  have bound (a) (ha : a∈l++g) := bd a (List.mem_append_left _ ha)
  have bg (a) (m : a∈g) := bound a (List.mem_append_right _ m)
  obtain ⟨j,le,small,p⟩ := supply (fun a h => bound a (List.mem_append_left _ h)) low
  have big := measure d g 8 (fun a h => highSize (bg a h) (high a h))
  obtain ⟨x,y,t,hp⟩ := baseline b
  have extra := measure d b 8 (by
    intro a h
    have n := (rest a h).1
    unfold Low at n
    omega)
  have fee : 55*b.length≤total RowN.r b+3*total (width d) b := by
    suffices ∀ r : List (Row G), (∀ a∈r, a∈b) → 55*r.length≤total RowN.r r+3*total (width d) r from
      this b (by simp)
    intro r
    induction r with
    | nil => simp [total]
    | cons a r ih =>
      intro sub
      have m := sub a (by simp)
      have := (residue (bd a (List.mem_append_right _ m)) (rest a m).2 (fun h => (rest a m).1 h.1)).1
      have := ih (fun c h => sub c (by simp [h]))
      change 55*(r.length+1)≤a.r+total RowN.r r+3*(width d a+total (width d) r)
      omega

  simp only [List.length_append,addTotal] at len cap
  by_cases room : j≤g.length
  · obtain ⟨u,v,q,c⟩ := strongRefund inj bg high j room
    have path := pathAppend (pathAppend p q) t
    rw [opposite,zero_add] at path
    have := valid _ _ path
    have eq : j=7*k := by omega
    rw [eq] at p
    exact ⟨List.length_eq_zero_iff.mp (by omega),by omega,by omega,by omega,p⟩
  obtain ⟨u,v,q,c⟩ := reverseMany inj bg high j (by omega) (by omega)
  have path := pathAppend (pathAppend p q) t
  rw [opposite,zero_add] at path
  have := valid _ _ path
  omega

structure Crossing (d : G) (l g : List (Row G)) (k D : Nat) : Prop where
  inj : Long d
  bd : ∀ a∈l++g, Bounded d a
  lo : ∀ a∈l, Low d a
  hi : ∀ a∈g, High d a
  ml : l.length=k
  mg : g.length=7*k
  widths : total (width d) g=8*g.length
  valid : Valid (l++g) D
  bill : 2*D=248*k
  path : Path l (mul d (7*k)) (255*l.length) 0

theorem Crossing.reorder (h : Crossing d l g k D) (p : g.Perm t) : Crossing d l t k D :=
  ⟨h.inj,fun a m => h.bd a ((p.append_left _).mem_iff.mpr m),h.lo,fun a m => h.hi _ (p.mem_iff.mpr m),
    h.ml,p.length_eq.symm.trans h.mg,by rw [←totalPerm _ p,←p.length_eq]; exact h.widths,
    valid_perm (p.append_left _) h.valid,h.bill,h.path⟩

theorem Crossing.bound (h : Crossing d l g k D) (m : a∈g) : Bounded d a :=
  h.bd a (List.mem_append_right _ m)

theorem Crossing.data (h : Crossing d l g k D) (m : a∈g) :
    width d a=8 ∧ 28≤a.r ∧ a.r≤30 := by
  have b := h.bound m
  have t := h.hi a m
  have p := highSize b t
  have q := h.widths
  obtain ⟨s,w⟩ := expose m
  have r := measure d s 8 (fun y hy => by
    have u := w.mem_iff.mpr (List.mem_cons_of_mem _ hy)
    exact highSize (h.bound u) (h.hi y u))
  rw [totalPerm _ w,w.length_eq] at q
  change width d a+total (width d) s=8*(s.length+1) at q
  have := b.1
  have := localPrice a
  have := t.1
  omega

theorem Crossing.stop (h : Crossing d l g k D) (p : Path g (mul (-d) (7*k)) u v) :
    u+g.length≤v := by
  have t := pathAppend h.path p
  rw [opposite] at t
  have := h.valid _ _ t
  have := h.ml
  have := h.mg
  have := h.bill
  omega

theorem Crossing.tail (h : Crossing d l g k D) (sub : ∀ a∈t, a∈g) :
    ∃ u v, Path t (mul (-d) t.length) u v ∧ v≤u+t.length := by
  obtain ⟨u,v,p,_,q⟩ := refund h.inj (l:=t)
    (fun a m => h.bound (sub _ m)) (fun a m => h.hi a (sub _ m)) _ (Nat.le_refl _)
  exact ⟨u,v,p,q⟩

theorem Crossing.reverseOne (h : Crossing d l (a::t) k D)
    (p : Step a (mul (-d) 1) x y) : x+1≤y := by
  obtain ⟨u,v,q,r⟩ := h.tail (t:=t) (fun b m => List.mem_cons_of_mem _ m)
  have v := Path.cons p q
  have len := h.mg
  rw [List.length_cons] at len
  rw [←mul_add,show 1+t.length=7*k by omega] at v
  have := h.stop v
  simp only [List.length_cons] at this
  omega

theorem Crossing.reverseTwo (h : Crossing d l (a::c::t) k D)
    (p : Step a (mul (-d) 2) x y) : x+c.r+2≤y := by
  obtain ⟨u,v,q,r⟩ := h.tail (t:=t) (fun b m => by simp [m])
  have top := c.fit
  have eq := c.len
  have w : Step c 0 c.hi c.lo := ⟨top,by omega,by rw [zero_add,c.eq]⟩
  have v := Path.cons p (Path.cons w q)
  have len := h.mg
  simp only [List.length_cons] at len
  rw [zero_add,←mul_add,show 2+t.length=7*k by omega] at v
  have := h.stop v
  simp only [List.length_cons] at this
  omega

theorem Crossing.compare (h : Crossing d l (a::c::t) k D) : c.r≤a.r := by
  obtain ⟨x,y,p,q⟩ := reverse h.inj (h.bound (a:=a) (by simp)) (h.hi _ (by simp))
    (k:=2) (by decide) (by decide)
  have := h.reverseTwo p
  omega

theorem Crossing.same (h : Crossing d l g k D) (big : 14≤k) :
    ∃ ρ, 28≤ρ ∧ ρ≤30 ∧ ∀ a∈g, a.r=ρ := by
  have len := h.mg
  cases g with
  | nil => simp at len; omega
  | cons a t =>
    have p := h.data (a:=a) (by simp)
    refine ⟨a.r,p.2.1,p.2.2,?_⟩
    intro b m
    rcases List.mem_cons.mp m with rfl|u
    · rfl
    obtain ⟨s,q⟩ := expose u
    have w := h.reorder (q.cons _)
    exact Nat.le_antisymm w.compare (w.reorder (List.Perm.swap b a s)).compare

#print axioms sizesAtCross
#print axioms Crossing.same

end Slope.Grid
