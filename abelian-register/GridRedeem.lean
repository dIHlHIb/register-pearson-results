import GridLedger
namespace Slope.Grid
open UniqueSum UniqueSum.Group Reserve
open RegisterLower (rightZero cancel)
variable {G : Type} [Group G] {d : G} {a : Row G} {l b g : List (Row G)}


private theorem back (all : ∀ a∈g, Coin d a) (n : Nat) (room : n≤g.length) :
    ∃ u v, Raw g (mul (-d) n) u v ∧ 31*g.length+v≤u+32*n := by
  induction g generalizing n with
  | nil =>
    simp at room
    subst n
    exact ⟨0,0,.nil,by simp⟩
  | cons a l ih =>
    cases n with
    | zero =>
      obtain ⟨x,y,t,c⟩ := zeroPath all
      have := coinSize all
      exact ⟨x,y,t,by omega⟩
    | succ n =>
      rw [List.length_cons] at room ⊢
      obtain ⟨u,v,t,c⟩ := ih (fun b h => all b (by simp [h])) n (by omega)
      have h := all a (by simp)
      obtain ⟨x,y,⟨hx,hy,eq⟩,fee⟩ := h.2.1.2.1
      rw [h.1.1,zero_add] at eq
      exact ⟨_,_,Raw.cons (a:=a) hx hy eq t,by omega⟩

private theorem spare (all : ∀ a∈g, Coin d a)
    (inj : ∀ i j, i<j → j≤14 → mul d i≠mul d j)
    (k : Nat) (room : k+42≤total q g) :
    ∃ u v, Raw g (mul d k) u v ∧ 31*g.length+v+32*k≤u := by
  induction g generalizing k with
  | nil => simp [total] at room
  | cons a l ih =>
    have rest : ∀ b∈l, Coin d b := fun b hb => all b (by simp [hb])
    have h := all a (by simp)
    have small := h.2.2
    have eq := endJump h inj
    change k+42≤q a+total q l at room
    by_cases z : k=0
    · subst k
      obtain ⟨x,y,t,c⟩ := zeroPath all
      have := coinSize all
      exact ⟨x,y,t,by omega⟩
    rw [List.length_cons]
    by_cases enough : q a≤k
    · obtain ⟨x,y,p,c⟩ := ih rest (k-q a) (by omega)
      have path := Raw.cons (a:=a) (Nat.le_refl _) (Nat.zero_le _) eq p
      rw [←mul_add,Nat.add_sub_of_le enough] at path
      exact ⟨_,_,path,by omega⟩
    have := coinSize rest
    obtain ⟨x,y,p,c⟩ := back rest (q a-k) (by omega)
    have path := Raw.cons (a:=a) (Nat.le_refl _) (Nat.zero_le _) eq p
    have sum : mul d (q a)+mul (-d) (q a-k)=mul d k := by
      rw [show mul d (q a)=mul d k+mul d (q a-k) by
        rw [←mul_add,Nat.add_sub_of_le (by omega)],add_assoc,opposite,rightZero]
    rw [sum] at path
    exact ⟨_,_,path,by omega⟩

private theorem sevenPay (all : ∀ a∈g, Coin d a) (eq : ∀ a∈g, q a=7)
    (inj : ∀ i j, i<j → j≤14 → mul d i≠mul d j)
    (k : Nat) (room : k≤g.length) :
    ∃ u v, Raw g (mul d (7*k)) u v ∧ 31*g.length+v+32*(7*k)≤u := by
  induction g generalizing k with
  | nil =>
    simp at room
    subst k
    exact ⟨0,0,.nil,by simp⟩
  | cons a l ih =>
    cases k with
    | zero =>
      obtain ⟨u,v,t,c⟩ := zeroPath all
      have := coinSize all
      exact ⟨u,v,t,by omega⟩
    | succ k =>
      rw [List.length_cons] at room ⊢
      obtain ⟨u,v,t,c⟩ := ih (fun b h => all b (by simp [h]))
        (fun b h => eq b (by simp [h])) k (by omega)
      have p := Raw.cons (a:=a) (Nat.le_refl _) (Nat.zero_le _) (endJump (all a (by simp)) inj) t
      rw [eq a (by simp),←mul_add,show 7+7*k=7*(k+1) by omega] at p
      exact ⟨_,_,p,by omega⟩

theorem redeem (all : ∀ a∈g, Coin d a) (inj : Long d)
    (k : Nat) (room : k≤total q g) (size : 49≤total q g)
    (cash : (∀ a∈g, a.r≠31 ∧ q a=7) → k+42≤total q g) :
    ∃ u v, Raw g (mul d k) u v ∧ 31*g.length+v+32*k≤u := by
  have short (i j) (lt : i<j) (le : j≤14) := inj i j lt (by omega)
  by_cases easy : k+42≤total q g
  · exact spare all short k easy
  by_cases small : ∃ a∈g, q a≤6
  · obtain ⟨a,ha,low⟩ := small
    obtain ⟨l,p⟩ := expose ha
    have len := p.length_eq
    have eq := totalPerm q p
    rw [List.length_cons] at len
    change total q g=q a+total q l at eq
    have rest (b) (hb : b∈l) := all b (p.mem_iff.mpr (by simp [hb]))
    obtain ⟨x,y,t,c⟩ := shortPay rest short (k-q a) (by omega)
    have := coinSize rest
    have path := Raw.cons (a:=a) (Nat.le_refl _) (Nat.zero_le _) (endJump (all a ha) short) t
    rw [←mul_add,Nat.add_sub_of_le (by omega)] at path
    exact ⟨_,_,reorder p.symm path,by omega⟩
  have sev (a) (m : a∈g) : q a=7 := by
    have := (all a m).2.2
    have n : ¬q a≤6 := fun h => small ⟨a,m,h⟩
    omega
  have ex : ∃ a∈g, a.r=31 := by
    apply Classical.byContradiction
    intro no
    exact easy (cash fun a h => ⟨fun e => no ⟨a,h,e⟩,sev a h⟩)
  obtain ⟨a,m,peak⟩ := ex
  obtain ⟨l,p⟩ := expose m
  have len := p.length_eq
  rw [List.length_cons] at len
  have := coinSize all
  let n := min l.length (k/7)
  obtain ⟨x,y,t,c⟩ := sevenPay (g:=l) (fun b h => all b (p.mem_iff.mpr (by simp [h])))
    (fun b h => sev b (p.mem_iff.mpr (by simp [h]))) short n (Nat.min_le_left _ _)
  let j := k-7*n
  have rank : j≤7 ∧ j+7*n=k := by unfold j n; omega
  have f := all a m
  have row : Full 7 31 a d := ⟨peak,sev a m,f.1,f.2.1⟩
  have e := fullTable (by decide) (by decide) short row (32*j+31) (by omega)
  rw [show (32*j+31)/(31+1)=j by omega] at e
  have path := Raw.cons (a:=a) (by omega : 32*j+31≤255) (Nat.zero_le _) e t
  rw [←mul_add,rank.2] at path
  exact ⟨_,_,reorder p.symm path,by omega⟩

#print axioms redeem
end Slope.Grid
