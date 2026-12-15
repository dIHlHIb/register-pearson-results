import CrossSmall
namespace Slope.Grid
open UniqueSum UniqueSum.Group Reserve
open RegisterLower (rightZero cancel)
variable {G : Type} [Group G] {d : G} {a b c : Row G} {l r t s : List (Row G)}
  {i j k n m u v x y p w D : Nat}
variable {f : Nat → Nat}

theorem crossSplit (inj : Long d) (bd : ∀ a∈l, Bounded d a)
    (gen : Generates d) (k : Nat) (size : 14≤k) (lenL : l.length=8*k)
    (ok : Valid l D) (root : bases l=0) (radius : total RowN.r l≤2*D)
    (plateau : 2*D=31*l.length) (limit : total (width d) l≤63*k)
    (cap : total (width d) l<(elems (G:=G)).length) :
    (∀ a∈l, Phase 255 31 d a.f) ∨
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
    have highBound := (richSum (d:=d) (c:=c)
      (fun a m => bounded next a (List.mem_append_right _ m)) rich).1
    have fee := bnd.1
    have totalW := limit
    rw [totalPerm (width d) next] at totalW
    have szNext := next.length_eq
    by_cases big : k+2≤c.length
    · obtain ⟨eq,form⟩ := funded inj (bounded next) rich (by omega)
        (valid_perm next ok) (by rwa [←basesPerm next]) (by rwa [←totalPerm RowN.r next])
        (by omega) (by
          -- The slope term may be tight at the crossing.
          omega)
        (by intro _; right; omega) (by omega) bnd.2
      exact .inl (fun a m => form _ (next.mem_iff.mp m))
    have hz : h.length=0 := by omega
    have excessCap : total (excess d) (h++(f++e))≤2 := by
      have := account d (h++(f++e))
      rw [addTotal (width d)] at totalW fee
      rw [List.length_append] at szNext fee
      omega
    have nh (a) (m : a∈h++(f++e)) : ¬High d a := by
      rw [List.length_eq_zero_iff.mp hz,List.nil_append] at m
      exact (skip _ m).1
    have form := nearCase inj gen (bounded next) nh rich excessCap (by omega)
      (valid_perm next ok) (by rwa [←basesPerm next]) (by rwa [←next.length_eq])
      (by rwa [←totalPerm _ next]) (by rwa [←totalPerm _ next])
    exact .inl (fun a m => form _ (next.mem_iff.mp m))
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
end Slope.Grid
