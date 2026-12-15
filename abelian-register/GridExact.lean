import GridBalance
import IntervalExact

namespace Slope.Grid
open UniqueSum UniqueSum.Group Reserve
open RegisterLower (rightZero cancel)
variable {G : Type} [Group G] {d : G} {a : Row G} {l b g : List (Row G)}

variable {c f h e : List (Row G)} {t M D : Nat}

theorem cut {α : Type} (P : α → Prop) (l : List α) :
    ∃ a b : List α, l.Perm (a++b) ∧ (∀ f∈a, P f) ∧ (∀ f∈b, ¬P f) := by
  induction l with
  | nil => exact ⟨[],[],by simp⟩
  | cons f l ih =>
    obtain ⟨a,b,p,x,y⟩ := ih
    by_cases z : P f
    · exact ⟨f::a,b,p.cons _,by simpa [z] using x,y⟩
    exact ⟨a,f::b,(p.cons f).trans List.perm_middle.symm,x,by simpa [z] using y⟩

theorem swap {N : Nat} (a b c e : List (RowN N G)) :
    (((a++b)++c)++e).Perm ((a++c)++(b++e)) := by
  have m : (b++c).Perm (c++b) := List.perm_append_comm
  simpa only [List.append_assoc] using (m.append_left a).append_right e

theorem deficit (inj : Long d)
    (bd : ∀ a∈(l++h)++e, Bounded d a)
    (low : ∀ a∈l, Low d a) (hi : ∀ a∈h, High d a) (eq : l.length=h.length)
    (skip : ∀ a∈e, ¬High d a ∧ ¬Rich d a)
    (ok : Valid ((l++h)++e) D) :
    55*((l++h)++e).length≤2*D+3*total (width d) ((l++h)++e) := by
  have sub (a) (m : a∈l++h) := bd a (List.mem_append_left _ m)
  obtain ⟨x,y,p,cost⟩ := matched inj sub low hi eq
  obtain ⟨u,v,base,r⟩ := baseline e
  obtain ⟨_,_,lim,_⟩ := supply (fun a m => sub a (List.mem_append_left _ m)) low
  have t := pathAppend p base
  rw [zero_add] at t
  have := ok _ _ t
  have := idleSum (fun a m => bd a (List.mem_append_right _ m)) skip
  rw [List.length_append,List.length_append,addTotal]
  omega

theorem splitForce (inj : Long d) (bd : ∀ a∈l, Bounded d a)
    (size : 96≤l.length) (ok : Valid l D) (root : bases l=0) (radius : total RowN.r l≤2*D)
    (top : 2*D≤31*l.length) (slope : 2*D+24*total (width d) l<220*l.length ∨
      2*D+24*total (width d) l=220*l.length ∧ 2*D+3≤31*l.length)
    (margin : 2*D=31*l.length → 8*total (width d) l+8≤63*l.length) :
    (2*D=31*l.length ∧ ∀ a∈l, Phase 255 31 d a.f) ∨
      ∃ u h e, l.Perm ((u++h)++e) ∧ (∀ a∈u, Low d a) ∧ (∀ a∈h, High d a) ∧
      (∀ a∈e, ¬Low d a ∧ ¬High d a) ∧ u.length≤h.length := by
  obtain ⟨low,b,p,lo,lg⟩ := cut (Low d) l
  obtain ⟨h,e,pb,hi,rest⟩ := cut (High d) b
  have perm : l.Perm ((low++h)++e) := p.trans (by rw [List.append_assoc]; exact pb.append_left _)
  have bounded {r : List (Row G)} (pr : l.Perm r) (a) (m : a∈r) := bd a (pr.mem_iff.mpr m)
  have out (a) (m : a∈e) : ¬Low d a ∧ ¬High d a :=
    ⟨lg a (pb.mem_iff.mpr (List.mem_append_right _ m)),rest a m⟩
  by_cases few : low.length≤h.length
  · exact Or.inr ⟨low,h,e,perm,lo,hi,out,few⟩
  obtain ⟨c,f,pc,rich,poor⟩ := cut (Rich d) low
  have sz := pc.length_eq
  rw [List.length_append] at sz
  have skip (a) (m : a∈f++e) : ¬High d a ∧ ¬Rich d a := by
    rcases List.mem_append.mp m with mf|me
    · have mm := pc.mem_iff.mpr (List.mem_append_right _ mf)
      have w : width d a≤7 := lo a mm
      have cap := bounded perm a (by simp [mm])
      exact ⟨fun y => by have := highSize cap y; omega,poor a mf⟩
    · exact ⟨rest a me,fun y => (out a me).1 y.1⟩
  have main := perm.trans ((pc.append_right h).append_right e)
  by_cases enough : h.length≤c.length
  · have ord := main.trans (swap c f h e)
    have bnd := ledger inj (bounded ord) rich hi enough skip (valid_perm ord ok)
    have next : l.Perm ((h++(f++e))++c) := by
      apply ord.trans
      rw [List.append_assoc c h]
      exact List.perm_append_comm
    have len : (h++(f++e)++c).length=c.length+h.length+(f++e).length := by
      rw [List.length_append,List.length_append]
      omega
    rw [←totalPerm (width d) ord,totalPerm (width d) next,←len] at bnd
    obtain ⟨eq,form⟩ := funded inj (bounded next) rich (by rwa [←next.length_eq])
      (valid_perm next ok) (by rwa [←basesPerm next]) (by rwa [←totalPerm RowN.r next])
      (by rw [←next.length_eq]; omega) (by rw [←next.length_eq,←totalPerm (width d) next]; omega)
      (by intro he; left; rw [←next.length_eq,←totalPerm (width d) next]; exact margin (by rwa [next.length_eq])) (by have := bnd.1; omega) bnd.2
    rw [←next.length_eq] at eq
    exact Or.inl ⟨eq,fun a m => form a (next.mem_iff.mp m)⟩
  let u := c++f.take (h.length-c.length)
  let v := f.drop (h.length-c.length)
  have split : u++v=c++f := by unfold u v; rw [List.append_assoc,List.take_append_drop]
  have n : u.length=h.length := by simp [u,List.length_take]; omega
  have ord : l.Perm ((u++h)++(v++e)) := by
    rw [←split] at main
    exact main.trans (swap u v h e)
  have lowu (a) (m : a∈u) : Low d a := by
    apply lo a
    apply pc.mem_iff.mpr
    rw [←split]
    exact List.mem_append_left _ m
  have pass (a) (m : a∈v++e) : ¬High d a ∧ ¬Rich d a := by
    apply skip a
    rcases List.mem_append.mp m with mv|me
    · exact List.mem_append_left _ (List.mem_of_mem_drop mv)
    exact List.mem_append_right _ me
  have z := deficit inj (bounded ord) lowu hi n pass (valid_perm ord ok)
  rw [←ord.length_eq,←totalPerm (width d) ord] at z
  omega

theorem force (inj : Long d) (bd : ∀ a∈l, Bounded d a)
    (size : 96≤l.length) (ok : Valid l D) (root : bases l=0) (radius : total RowN.r l≤2*D)
    (top : 2*D≤31*l.length) (slope : 2*D+24*total (width d) l<220*l.length)
    (margin : 2*D=31*l.length → 8*total (width d) l+8≤63*l.length) :
    2*D=31*l.length ∧ ∀ a∈l, Phase 255 31 d a.f := by
  rcases splitForce inj bd size ok root radius top (.inl slope) margin with h|⟨u,v,w,p,a,b,c,f⟩
  · exact h
  have := manyHigh inj (fun a m => bd a (p.mem_iff.mpr m)) a b c f (valid_perm p ok)
  rw [←p.length_eq,←totalPerm (width d) p] at this
  omega

theorem alternative (inj : Long d) (bd : ∀ a∈l, Bounded d a)
    (size : 96≤l.length) (ok : Valid l D) (root : bases l=0) (radius : total RowN.r l≤2*D) :
    31*l.length≤2*D ∨ 220*l.length≤2*D+24*total (width d) l := by
  by_cases top : 31*l.length≤2*D
  · exact Or.inl top
  by_cases slope : 220*l.length≤2*D+24*total (width d) l
  · exact Or.inr slope
  have := force inj bd size ok root radius (by omega) (by omega) (by omega)
  omega

theorem converse (f : Register.Feasible t 255 D M) (many : 96≤t) :
    31*t≤2*D ∨ 220*t+24≤2*D+24*M := by
  by_cases top : 31*t≤2*D
  · exact Or.inl top
  by_cases budget : 220*t+24≤2*D+24*M
  · exact Or.inr budget
  obtain ⟨G,s,rfl,e,dec,works⟩ := f
  obtain ⟨l,len,safe,valid,z,r⟩ := rootedWitness works
  obtain ⟨d,w,ws,low,high,span⟩ := lift safe (by omega)
  have := other l
  have inj : Long d := fun i j ij hj => injSpan safe span i j ij (by omega)
  obtain ⟨cap,bd⟩ := widths ws
  have := alternative inj bd (by omega) valid z r
  omega

theorem frontier (many : 96≤t) (lo : 7*t+1≤M) (hi : M≤8*t+1) :
    Register.Feasible t 255 D M ↔ min (31*t) (28*t+24*(8*t+1-M))≤2*D := by
  constructor
  · intro f
    have := converse f many
    omega
  intro h
  exact IntervalRows.physical ((IntervalRows.byte (by omega : 2≤t)
    (show M+(8*t+1-M)=8*t+1 by omega) (by omega)).mpr h)

theorem threshold : Register.Feasible 256 255 3967 M ↔ 2018≤M := by
  constructor
  · intro f
    have := converse f (by decide)
    omega
  intro hm
  exact IntervalRows.physical (IntervalRows.gap.mpr hm)

#print axioms force
#print axioms alternative
#print axioms converse
#print axioms frontier
#print axioms threshold
end Slope.Grid
