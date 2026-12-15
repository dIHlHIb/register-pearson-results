import GridDraw
namespace Slope.Grid
open UniqueSum UniqueSum.Group Reserve
open RegisterLower (rightZero cancel)
variable {G : Type} [Group G] {d : G} {a : Row G} {l b g : List (Row G)}

variable {c e h : List (Row G)} {D : Nat}

noncomputable def burden (d : G) (a : Row G) := 8-width d a+waste a

theorem idle (bd : Bounded d a) (nh : ¬High d a) (nr : ¬Rich d a) :
    55+2*burden d a≤a.r+3*width d a := by
  have r := residue bd nh nr
  have tab : ∀ i : Fin 256, let j := 255/(i.val+1)
    (j≤4 → 71≤i.val+5*j) ∧ (j≤6 → 66≤i.val+5*j) := by
    set_option maxRecDepth 8192 in decide
  have c := tab ⟨a.r,by have := a.len; have := a.fit; omega⟩
  dsimp only at c
  have := basicLevels a
  have := bd.1
  unfold Rich Low Exact at nr
  rw [burden,waste]
  split <;> omega

theorem idleSum (bd : ∀ a∈e, Bounded d a)
    (skip : ∀ a∈e, ¬High d a ∧ ¬Rich d a) :
    55*e.length+2*total (burden d) e≤total RowN.r e+3*total (width d) e := by
  induction e with
  | nil => simp [total]
  | cons a e ih =>
    have m := skip a (by simp)
    have := idle (bd a (by simp)) m.1 m.2
    have := ih (fun a h => bd a (by simp [h])) (fun a h => skip a (by simp [h]))
    change 55*(e.length+1)+2*(burden d a+total (burden d) e)≤
      a.r+total RowN.r e+3*(width d a+total (width d) e)
    omega

theorem richSum (bd : ∀ a∈c, Bounded d a) (rich : ∀ a∈c, Rich d a) :
    total (width d) c≤7*c.length ∧
    66*c.length≤total RowN.r c+5*total (width d) c ∧
    ((∀ a∈c, a.r≠31 ∧ width d a=7) → 67*c.length≤total RowN.r c+5*total (width d) c) := by
  induction c with
  | nil => simp [total]
  | cons a c ih =>
    have n : width d a≤7 := (rich a (by simp)).1
    have := (bd a (by simp)).1
    have := rent a
    obtain ⟨u,v,w⟩ := ih (fun a h => bd a (by simp [h])) (fun a h => rich a (by simp [h]))
    simp only [List.length_cons,show total (width d) (a::c)=width d a+total (width d) c from rfl,
      show total RowN.r (a::c)=a.r+total RowN.r c from rfl]
    refine ⟨by omega,by omega,?_⟩
    intro flat
    have := w (fun a h => flat a (by simp [h]))
    have := flat a (by simp)
    omega

theorem heavy (bd : ∀ a∈h, Bounded d a) (hi : ∀ a∈h, High d a) :
    total (burden d) h=0 := by
  induction h with
  | nil => rfl
  | cons a l ih =>
    have A := hi a (by simp)
    have := highSize (bd a (by simp)) A
    have := A.1
    have := ih (fun a h => bd a (by simp [h])) (fun a h => hi a (by simp [h]))
    change burden d a+total (burden d) l=0
    rw [burden,waste,if_neg (by omega)]
    omega

private theorem pricesAfter {u v : List (Row G)} (inj : Long d)
    (bd : ∀ a∈((u++v)++h)++e, Bounded d a)
    (low : ∀ a∈u, Low d a) (hi : ∀ a∈h, High d a) (eq : u.length=h.length)
    (skip : ∀ a∈e, ¬High d a ∧ ¬Rich d a) (ok : Valid (((u++v)++h)++e) D) :
    127*h.length+total RowN.r v+55*e.length+2*total (burden d) e ≤
      2*D+3*(total (width d) u+total (width d) h+total (width d) e)+2*total (width d) u := by
  have p : (((u++v)++h)++e).Perm ((u++h)++(v++e)) := by
    have m : (v++h).Perm (h++v) := List.perm_append_comm
    simpa only [List.append_assoc] using (m.append_left u).append_right e
  obtain ⟨x,y,t,cost⟩ := matched inj (fun a m => bd a (p.mem_iff.mpr (List.mem_append_left _ m))) low hi eq
  obtain ⟨i,j,r,price⟩ := baseline (v++e)
  have z := pathAppend t r
  rw [zero_add] at z
  have := valid_perm p ok _ _ z
  have := idleSum (fun a m => bd a (by simp [m])) skip
  rw [addTotal] at cost price
  omega

theorem ledger (inj : Long d) (bd : ∀ a∈(c++h)++e, Bounded d a)
    (rich : ∀ a∈c, Rich d a) (hi : ∀ a∈h, High d a) (size : h.length≤c.length)
    (skip : ∀ a∈e, ¬High d a ∧ ¬Rich d a) (ok : Valid ((c++h)++e) D) :
    55*(c.length+h.length+e.length)+2*total (burden d) (h++e)+14*c.length+6*h.length ≤
      2*D+3*total (width d) ((c++h)++e)+3*c.length+2*total (width d) c ∧
    ((∀ a∈c, a.r≠31 ∧ width d a=7) →
    55*(c.length+h.length+e.length)+2*total (burden d) (h++e)+14*c.length ≤
      2*D+3*total (width d) ((c++h)++e)+2*c.length+2*total (width d) c) := by
  let u := c.take h.length
  let v := c.drop h.length
  have split : u++v=c := List.take_append_drop _ _
  have eq : u.length=h.length := by simp [u,List.length_take,Nat.min_eq_left size]
  have len := congrArg List.length split
  rw [List.length_append] at len
  have sub (a) (m : a∈v) : a∈c := split ▸ List.mem_append_right u m
  have z := pricesAfter (u:=u) (v:=v) inj (by rw [split]; exact bd)
    (fun a m => (rich a (split ▸ List.mem_append_left v m)).1) hi eq skip (by rw [split]; exact ok)
  have r := richSum (fun a m => bd a (by simp [sub a m])) (fun a m => rich a (sub a m))
  have bound := (richSum (c:=c) (fun a m => bd a (by simp [m])) rich).1
  have totalEq := addTotal (width d) u v
  rw [split] at totalEq
  have zero := heavy (fun a m => bd a (by simp [m])) hi
  simp only [addTotal]
  refine ⟨by omega,?_⟩
  intro flat
  have := r.2.2 (fun a m => flat a (sub a m))
  omega

#print axioms ledger
end Slope.Grid
