import GridSloped
namespace Slope.Grid
open UniqueSum UniqueSum.Group Reserve
open RegisterLower (rightZero cancel)
variable {G : Type} [Group G] {d : G} {a b c : Row G} {l r t s : List (Row G)}
  {i j k n m u v x y p w D : Nat}
variable {f : Nat → Nat}


def Turn (d : G) (a : Row G) (i j x y : Nat) :=
  ∃ z, Step a z x y ∧ mul d i=z+mul d j

def Flow (d : G) (l : List (Row G)) (i j x y : Nat) :=
  ∃ z, Path l z x y ∧ mul d i=z+mul d j

theorem Flow.cons {k m u v : Nat} (r : Turn d a i j x y) (h : Flow d l k m u v) :
    Flow d (a::l) (i+k) (j+m) (x+u) (y+v) := by
  obtain ⟨z,s,e⟩ := r
  obtain ⟨b,p,t⟩ := h
  refine ⟨_,.cons s p,?_⟩
  rw [mul_add,mul_add,e,t,add_assoc,←add_assoc (mul d j),add_comm (mul d j),add_assoc,add_assoc]

theorem Flow.stop (ok : Valid l D) (h : Flow d l i j x y) (e : i=j) : x≤y+2*D := by
  obtain ⟨z,p,u⟩ := h
  rw [e] at u
  have z0 := cancelR _ _ _ (u.symm.trans (zero_add _).symm)
  rw [z0] at p
  exact ok _ _ p

structure Top (d : G) (a : Row G) : Prop where
  bd : Bounded d a
  high : High d a
  endp : width d a=8
  rad : a.r=28

structure Label (d : G) (a : Row G) (f : Nat → Nat) : Prop where
  fill : IntervalRows.Filled 255 f
  last : f 255=8
  atVal : ∀ x, x≤255 → a.f x=mul d (f x)+a.f 0

theorem topRows (inj : Long d) (bd : ∀ a∈l, Bounded d a) (size : 96≤l.length)
    (ok : Valid l D) (root : bases l=0) (rad : total RowN.r l≤2*D)
    (cap : total (width d) l≤8*l.length) (eq : 2*D=28*l.length) :
    ∀ a∈l, Top d a := by
  rcases splitForce inj bd size ok root rad (by omega) (by omega) (by omega)
    with form|⟨u,g,b,p,low,high,rest,order⟩
  · omega
  have all (a) (m : a∈(u++g)++b) := bd a (p.mem_iff.mpr m)
  obtain ⟨rfl,_,hi,_,bill⟩ := pinnedSizes inj all low high rest order (valid_perm p ok)
    (by rw [←p.length_eq]; omega) (by rw [←p.length_eq,←totalPerm (width d) p]; omega)
  have len := p.length_eq
  simp only [List.length_append,List.length_nil] at len
  have empty := List.length_eq_zero_iff.mp (show u.length=0 by omega)
  simp only [empty,List.nil_append,List.append_nil] at p
  have h (a) (m : a∈l) := high _ (p.mem_iff.mp m)
  have exactW (a) (m : a∈l) : width d a=8 := by
    obtain ⟨t,q⟩ := expose m
    have lo := highSize (bd _ m) (h _ m)
    have bound := measure d t 8 (fun y hy => by
      have n := q.mem_iff.mpr (List.mem_cons_of_mem a hy)
      exact highSize (bd _ n) (h _ n))
    rw [totalPerm _ q,q.length_eq,List.length_cons] at cap
    change width d a+total (width d) t≤_ at cap
    omega
  have lo (a) (m : a∈l) : 28≤a.r := by
    have := localPrice a
    have := (bd _ m).1
    have := exactW a m
    omega
  intro a m
  refine ⟨bd _ m,h _ m,exactW a m,?_⟩
  obtain ⟨t,q⟩ := expose m
  have base (r : List (Row G)) (s : ∀ y∈r, y∈l) : 28*r.length≤total RowN.r r := by
    induction r with
    | nil => exact Nat.le_refl _
    | cons b r ih =>
      have := lo b (s _ (by simp))
      have := ih (fun y hy => s _ (by simp [hy]))
      change 28*(r.length+1)≤b.r+total RowN.r r; omega
  have := base t (fun y hy => q.mem_iff.mpr (List.mem_cons_of_mem a hy))
  rw [totalPerm _ q] at rad
  rw [q.length_eq,List.length_cons] at eq
  change a.r+total RowN.r t≤_ at rad
  have := lo a m
  omega

theorem Top.zero (h : Top d a) (inj : Long d) : a.base=0 :=
  (decoded inj h.bd h.high.2).2.1.1

theorem Top.label (h : Top d a) (inj : Long d) : ∃ f, Label d a f := by
  obtain ⟨e,_,_,f,fill,z,atV⟩ := decoded inj h.bd h.high.2
  have := h.endp
  exact ⟨f,fill,by omega,atV⟩

theorem Label.turn (g : Label d a f) (z : a.base=0) (hx : x≤255) (hy : y≤255)
    (cost : f x+j=f y+i) : Turn d a i j x y := by
  let r := delta (a.f x) (a.f y)
  have e : a.f x=r+a.f y := (delta_spec _ _).symm
  refine ⟨r,⟨hx,hy,by rw [z,zero_add,e]⟩,?_⟩
  rw [g.atVal x hx,g.atVal y hy,←add_assoc] at e
  have s := cancelR _ _ _ e
  apply cancelR _ _ (mul d (f y))
  rw [add_assoc,add_comm (mul d j),←add_assoc,←s,←mul_add d (f x) j,cost,mul_add,add_comm]

theorem Top.down (a1 : Top d a) (inj : Long d) :
    ∃ x y, Turn d a 0 1 x y ∧ y≤x+1 := by
  obtain ⟨x,y,u,z⟩ := (decoded inj a1.bd a1.high.2).2.2.1.2.1
  exact ⟨_,_,⟨_,u,by rw [show mul d 1=d from rightZero _,neg_add]; rfl⟩,z⟩

theorem plainFlow (d : G) (hs : ∀ a∈l, Top d a) : ∃ x y, Flow d l 0 0 x y ∧ x=y+28*l.length := by
  obtain ⟨u,v,p,e⟩ := baseline l
  have r : total RowN.r l=28*l.length := by
    clear p e
    induction l with
    | nil => rfl
    | cons a l ih =>
      have := ih (fun b m => hs b (by simp [m]))
      have := (hs a (by simp)).rad
      change a.r+total RowN.r l=28*(l.length+1); omega
  exact ⟨_,_,⟨_,p,(zero_add _).symm⟩,by omega⟩

#print axioms topRows

end Slope.Grid
