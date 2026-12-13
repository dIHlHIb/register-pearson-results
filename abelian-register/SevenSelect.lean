import SlopeSpan
import SlopeRescue

namespace Slope.Seven
open UniqueSum UniqueSum.Group
variable {G : Type} [Group G]

noncomputable def helpers7 (d : G) (l : List (Row G)) : Nat := by
  classical
  exact total (fun a => if Straight a d ∧ 7≤q a then 1 else 0) l

private theorem table : ∀ r : Fin 256, 66≤r.val+5*(255/(r.val+1)) := by
  set_option maxRecDepth 8192 in decide

theorem price (a : Row G) : 66≤a.r+5*q a := by
  have low := basicLevels a
  have bound := table ⟨a.r,by have := a.fit; have := a.len; omega⟩
  simp only at bound
  omega

private noncomputable def floorPrice (a : Row G) : Nat := 66-5*q a

private theorem select {l : List (Row G)} {w : Nat} {d : G}
    (h : Widths d l w) (k : Nat) (hk : k=0 ∨ w+k≤7*l.length) :
    ∃ hi rest, l.Perm (hi++rest) ∧ hi.length≤k ∧ helpers7 d l=helpers7 d rest ∧
    ∃ z, z≤6*hi.length ∧
      66*l.length+27*k+32*z≤5*w+255*hi.length+total floorPrice rest ∧
      ∃ u v, Path hi (mul d z) u v ∧ v+255*hi.length≤u := by
  classical
  induction h generalizing k with
  | nil =>
    have zero : k=0 := by simp at hk; omega
    subst k
    exact ⟨[],[],List.Perm.refl _,by simp,rfl,0,by simp,by simp [total],0,0,.nil,by simp⟩
  | @cons a l n w low cap more ih =>
    rw [List.length_cons] at hk ⊢
    have splitCount (s : List (Row G)) : helpers7 d (a::s)=
        (if Straight a d ∧ 7≤q a then 1 else 0)+helpers7 d s := rfl
    by_cases take : n<7 ∧ 0<k
    · obtain ⟨hi,r,p,size,same,z,cost,budget,u,v,t,qv⟩ := ih (k-(7-n)) (by omega)
      obtain ⟨i,le,step⟩ := fullStep a d n cap
      have notHelp : ¬(Straight a d ∧ 7≤q a) := by omega
      refine ⟨a::hi,r,p.cons _,by simp only [List.length_cons]; omega,
        by simp [splitCount,notHelp,same],i+z,by simp only [List.length_cons]; omega,
        ?_,255+u,0+v,?_,?_⟩
      · rw [List.length_cons]
        omega
      · rw [mul_add]
        exact Path.cons step t
      · rw [List.length_cons]
        omega
    · obtain ⟨hi,r,p,size,same,z,cost,budget,u,v,t,qv⟩ := ih k (by omega)
      refine ⟨hi,a::r,(p.cons a).trans List.perm_middle.symm,size,
        by simp only [splitCount,same],z,cost,?_,u,v,t,qv⟩
      change _≤5*(n+w)+255*hi.length+((66-5*q a)+total floorPrice r)
      omega

private theorem reversePath (d : G) (l : List (Row G)) (i : Nat) (room : i≤helpers7 d l) :
    ∃ u v, Path l (mul (-d) i) u v ∧ total floorPrice l+v≤u+32*i := by
  classical
  induction l generalizing i with
  | nil =>
    have : i=0 := Nat.eq_zero_of_le_zero room
    subst i
    exact ⟨0,0,.nil,Nat.le_refl _⟩
  | cons a l ih =>
    have cnt : helpers7 d (a::l)=(if Straight a d ∧ 7≤q a then 1 else 0)+helpers7 d l := rfl
    rw [cnt] at room
    by_cases enough : i≤helpers7 d l
    · obtain ⟨u,v,path,fit⟩ := ih i enough
      have step : Step a 0 a.hi a.lo :=
        ⟨a.fit,by have := a.len; have := a.fit; omega,by simpa only [zero_add] using a.eq⟩
      have walk := Path.cons step path
      rw [zero_add] at walk
      refine ⟨_,_,walk,?_⟩
      change (66-5*q a)+total floorPrice l+(a.lo+v)≤a.hi+u+32*i
      have p := price a
      have e := a.len
      omega
    · by_cases active : Straight a d ∧ 7≤q a
      · rw [if_pos active] at room
        cases i with
        | zero => omega
        | succ i =>
          obtain ⟨u,v,path,fit⟩ := ih i (by omega)
          obtain ⟨x,y,step,cheap⟩ := active.1.2.1
          refine ⟨_,_,Path.cons step path,?_⟩
          change (66-5*q a)+total floorPrice l+(y+v)≤x+u+32*(i+1)
          have := active.2
          omega
      · rw [if_neg active] at room
        omega

private theorem negMult (d : G) (i : Nat) : mul d i+mul (-d) i=0 := by
  induction i with
  | zero => exact zero_add _
  | succ i ih =>
    change (d+mul d i)+(-d+mul (-d) i)=0
    rw [add_assoc,←add_assoc (mul d i),add_comm (mul d i) (-d),add_assoc (-d),ih,
      RegisterLower.rightZero,add_comm,neg_add]

private theorem pathAppend {a b : List (Row G)} {g h : G} {p q x y : Nat}
    (left : Path a g p q) (right : Path b h x y) :
    Path (a++b) (g+h) (p+x) (q+y) := by
  induction left with
  | nil => simpa only [List.nil_append,zero_add,Nat.zero_add] using right
  | cons step _ ih =>
    simpa only [List.cons_append,add_assoc,Nat.add_assoc] using Path.cons step ih

/-- Every selected low-width row has q≤6, so all counted helper rows
    survive. At most six reverse steps per selected row are needed. -/
theorem lowerSix {l : List (Row G)} {w k D : Nat} {d : G}
    (h : Widths d l w) (hk : w+k≤7*l.length) (v : Valid l D) (hh : 6*k≤helpers7 d l) :
    31*l.length+32*k≤2*D := by
  obtain ⟨hi,r,perm,size,same,z,cost,budget,u,w,leading,gain⟩ := select h k (Or.inr hk)
  obtain ⟨x,y,trailing,loss⟩ := reversePath d r z (by omega)
  have walk := pathAppend leading trailing
  rw [negMult] at walk
  have bound := valid_perm perm v _ _ walk
  omega

theorem lower {l : List (Row G)} {w k D : Nat} {d : G}
    (h : Widths d l w) (hk : w+k≤7*l.length) (v : Valid l D) (hh : 7*k≤helpers7 d l) :
    31*l.length+32*k≤2*D :=
  lowerSix h hk v (by omega)

#print axioms price
#print axioms lowerSix
#print axioms lower
end Slope.Seven
