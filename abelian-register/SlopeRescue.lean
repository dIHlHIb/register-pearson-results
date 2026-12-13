import SlopeWitness
import SlopeLocal

namespace Slope
open UniqueSum UniqueSum.Group
variable {N : Nat} {G : Type} [Group G]

noncomputable def helpers (d : G) (l : List (Row G)) : Nat := by
  classical
  exact total (fun a => if Straight a d ∧ a.r≤28 then 1 else 0) l

private theorem sumPerm {s t : List Nat} (h : s.Perm t) : s.sum=t.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap _ _ _ => simp [Nat.add_left_comm]
  | trans _ _ h k => exact h.trans k

theorem sumCat (s t : List Nat) : (s++t).sum=s.sum+t.sum := by
  induction s with
  | nil => simp
  | cons a s ih => simp [ih,Nat.add_assoc]

private theorem baseStep (a : RowN N G) : Step a 0 a.hi a.lo :=
  ⟨a.fit,by have := a.fit; have := a.len; omega,by simpa only [zero_add] using a.eq⟩

private theorem negMult (d : G) (i : Nat) : mul d i + mul (-d) i=0 := by
  induction i with
  | zero => exact zero_add _
  | succ i ih =>
    change (d+mul d i)+(-d+mul (-d) i)=0
    rw [add_assoc,←add_assoc (mul d i),add_comm (mul d i) (-d),add_assoc (-d),ih,
      RegisterLower.rightZero,add_comm,neg_add]

/-- Replacing i baseline steps by reverse steps costs at most 29i of the
    baseline gain. Each replaced step uses a different list entry. -/
private theorem reversePath (d : G) (l : List (Row G)) (i : Nat) (room : i≤helpers d l) :
    ∃ u v, Path l (mul (-d) i) u v ∧ total RowN.r l+v≤u+29*i := by
  classical
  induction l generalizing i with
  | nil =>
    have eq : i=0 := Nat.eq_zero_of_le_zero room
    subst i
    exact ⟨0,0,.nil,Nat.le_refl _⟩
  | cons a l ih =>
    have n : helpers d (a::l) = (if Straight a d ∧ a.r≤28 then 1 else 0) + helpers d l := rfl
    rw [n] at room
    by_cases enough : i≤helpers d l
    · obtain ⟨u,v,path,b⟩ := ih i enough
      have next := Path.cons (baseStep a) path
      rw [zero_add] at next
      refine ⟨_,_,next,?_⟩
      change a.r+total RowN.r l+(a.lo+v)≤a.hi+u+29*i
      have := a.len
      omega
    · by_cases helps : Straight a d ∧ a.r≤28
      · rw [if_pos helps] at room
        have pos : 0<i := by omega
        cases i with
        | zero => omega
        | succ i =>
          obtain ⟨u,v,path,b⟩ := ih i (by omega)
          obtain ⟨x,y,step,cheap⟩ := helps.1.2.1
          refine ⟨_,_,Path.cons step path,?_⟩
          change a.r+total RowN.r l+(y+v)≤x+u+29*(i+1)
          have := helps.2
          omega
      · rw [if_neg helps] at room
        omega

private theorem prices (l : List (Row G)) : 52*l.length≤total RowN.r l+3*total q l := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a l ih =>
    change 52*(l.length+1)≤a.r+total RowN.r l+3*(q a+total q l)
    have h := localPrice a
    omega

theorem fullStep (a : RowN N G) (d : G) (j : Nat)
    (cover : ∀ x, B a x → ∃ i, i≤j ∧ x=mul d i) :
    ∃ i, i≤j ∧ Step a (mul d i) N 0 := by
  by_cases large : N≤a.r
  · have hi := a.fit
    have len := a.len
    have h := baseStep a
    rw [show a.hi=N by omega,show a.lo=0 by omega] at h
    exact ⟨0,Nat.zero_le _,h⟩
  · let x := delta (a.f N) (a.base+a.f 0)
    have step : Step a x N 0 := ⟨by omega,by omega,(delta_spec _ _).symm⟩
    obtain ⟨i,ij,eq⟩ := cover x (Or.inr ⟨N,0,step,by omega⟩)
    exact ⟨i,ij,eq ▸ step⟩

theorem rescue {l : List (Row G)} {D : Nat} {d : G} (v : Valid l D) (hh : 8≤helpers d l)
    (bad : ∃ (a : Row G) (rest : List (Row G)) (j : Nat), l.Perm (a::rest) ∧
      j≤7 ∧ (∀ x, B a x → ∃ i, i≤j ∧ x=mul d i) ∧ j+total q rest<8*l.length) :
    14*l.length+12≤D := by
  classical
  obtain ⟨a,rest,j,perm,small,cover,bound⟩ := bad
  have order := valid_perm perm v
  have len : l.length=rest.length+1 := perm.length_eq
  have n : helpers d l = (if Straight a d ∧ a.r≤28 then 1 else 0)+helpers d rest :=
    sumPerm (perm.map _)
  obtain ⟨i,ij,step⟩ := fullStep a d j cover
  have room : i≤helpers d rest := by split at n <;> omega
  obtain ⟨u,w,path,budget⟩ := reversePath d rest i room
  have next := Path.cons step path
  rw [negMult] at next
  have valid := order _ _ next
  have expense := prices rest
  omega

theorem priceHelpers (d : G) (good : List (Row G))
    (h : ∀ a ∈ good, Tight a ∧ Straight a d) :
    31*good.length ≤ total RowN.r good+6*helpers d good := by
  classical
  induction good with
  | nil => exact Nat.le_refl 0
  | cons a good ih =>
    have ha := h a (by simp)
    have tail := ih (fun b hb => h b (by simp [hb]))
    change 31*(good.length+1) ≤ a.r+total RowN.r good+
      6*((if Straight a d ∧ a.r≤28 then 1 else 0)+helpers d good)
    rcases tightTypes ha.1 with ⟨eq,_⟩ | ⟨eq,_⟩ | ⟨eq,_⟩ <;> simp [eq,ha.2] <;> omega

theorem enough {good bad : List (Row G)} {d : G} (lg : 218≤(bad++good).length)
    (bd : bad.length≤19) (hr : total RowN.r (bad++good)≤28*(bad++good).length+22)
    (ht : ∀ a ∈ good, Tight a ∧ Straight a d) : 8≤helpers d (bad++good) := by
  have h := priceHelpers d good ht
  have base : total RowN.r (bad++good)=total RowN.r bad+total RowN.r good := by
    simp [total,sumCat]
  have cnt : helpers d (bad++good)=helpers d bad+helpers d good := by
    simp [helpers,total,sumCat]
  rw [List.length_append] at lg hr
  omega

private theorem helperCap (d : G) (l : List (Row G)) : helpers d l≤l.length := by
  classical
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a l ih =>
    change (if Straight a d ∧ a.r≤28 then 1 else 0)+helpers d l≤l.length+1
    split <;> omega

private theorem pathAppend {a b : List (Row G)} {g h : G} {p q x y : Nat}
    (left : Path a g p q) (right : Path b h x y) :
    Path (a++b) (g+h) (p+x) (q+y) := by
  induction left with
  | nil => simpa only [List.nil_append,zero_add,Nat.zero_add] using right
  | cons step _ ih =>
    simpa only [List.cons_append,add_assoc,Nat.add_assoc] using Path.cons step ih

theorem rescueMany {l hi rest : List (Row G)} {d : G} {k D : Nat} (v : Valid l D)
    (hh : 8*k≤helpers d l) (perm : l.Perm (hi++rest)) (size : hi.length≤k)
    (pick : ∃ z, z≤7*hi.length ∧ 28*l.length+24*k+29*z≤255*hi.length+total RowN.r rest ∧
      ∃ u w, Path hi (mul d z) u w ∧ w+255*hi.length≤u) :
    14*l.length+12*k≤D := by
  obtain ⟨z,small,budget,u,w,leading,gain⟩ := pick
  have counts : helpers d l=helpers d (hi++rest) := sumPerm (perm.map _)
  have sum : helpers d (hi++rest)=helpers d hi+helpers d rest := by
    simp [helpers,total,sumCat]
  have cap := helperCap d hi
  obtain ⟨x,y,trailing,loss⟩ := reversePath d rest z (by omega)
  have walk := pathAppend leading trailing
  rw [negMult] at walk
  have bound := valid_perm perm v _ _ walk
  omega

private theorem enoughAt {good bad : List (Row G)} {d : G} {k : Nat}
    (lg : 241*k≤(bad++good).length+23) (bd : bad.length+2≤21*k)
    (hr : total RowN.r (bad++good)+2≤28*(bad++good).length+24*k)
    (ht : ∀ a ∈ good, Tight a ∧ Straight a d) : 8*k≤helpers d (bad++good) := by
  have h := priceHelpers d good ht
  have base : total RowN.r (bad++good)=total RowN.r bad+total RowN.r good := by
    simp [total,sumCat]
  have cnt : helpers d (bad++good)=helpers d bad+helpers d good := by
    simp [helpers,total,sumCat]
  rw [List.length_append] at lg hr
  omega

theorem enoughMany {good bad : List (Row G)} {d : G} {k : Nat}
    (lg : 241*k≤(bad++good).length) (bd : bad.length+2≤21*k)
    (hr : total RowN.r (bad++good)+2≤28*(bad++good).length+24*k)
    (ht : ∀ a ∈ good, Tight a ∧ Straight a d) : 8*k≤helpers d (bad++good) :=
  enoughAt (by omega) bd hr ht

#print axioms fullStep
#print axioms rescueMany
#print axioms enoughMany
#print axioms rescue
#print axioms enough
end Slope
