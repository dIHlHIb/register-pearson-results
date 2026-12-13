import ReserveLift

namespace Slope.Reserve
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero)
variable {G : Type} [Group G] {d : G} {a : Row G} {g : List (Row G)}

theorem neutral (h : Coin d a) :
    a.f a.hi=0+a.f a.lo ∧
    45≤a.r+2*q a ∧ 4*(7-q a)≤a.r-31 := by
  have price : ∀ i : Fin 256, let j := 255/(i.val+1)
      5≤j → j≤7 → 45≤i.val+2*j ∧ 4*(7-j)≤i.val-31 := by
    set_option maxRecDepth 8192 in decide
  have := a.fit
  have := a.len
  have b := price ⟨a.r,by omega⟩
  change 5≤255/(a.r+1) → 255/(a.r+1)≤7 → _ at b
  have eq := h.1.2.1
  have := h.2.2
  have z := b (by omega) (by omega)
  change 45≤a.r+2*(255/(a.r+1)) ∧ 4*(7-255/(a.r+1))≤a.r-31 at z
  rw [←eq] at z
  exact ⟨by rw [a.eq,h.1.1],z⟩

theorem zeroPath (all : ∀ a∈g, Coin d a) :
    ∃ u v, Raw g 0 u v ∧ 45*g.length+v≤u+2*total q g := by
  induction g with
  | nil => exact ⟨0,0,.nil,by simp [total]⟩
  | cons a g ih =>
    obtain ⟨u,v,raw,h⟩ := ih (fun b hb => all b (by simp [hb]))
    have := a.fit
    have := a.len
    obtain ⟨eq,pay,_⟩ := neutral (all a (by simp))
    have path := Raw.cons (a:=a) a.fit (by omega) eq raw
    rw [zero_add] at path
    refine ⟨_,_,path,?_⟩
    change 45*(g.length+1)+(a.lo+v)≤a.hi+u+2*(q a+total q g)
    omega

theorem endJump (h : Coin d a)
    (inj : ∀ i j, i<j → j≤14 → mul d i≠mul d j) :
    a.f 255=mul d (q a)+a.f 0 := by
  have qc := h.2.2
  let x := fun i => if i=q a then 255 else i*(a.r+1)
  have limit : q a*(a.r+1)≤255 := by
    rw [h.1.2.1]
    exact Nat.div_mul_le_self _ _
  have upper (i) (le : i≤q a) : i*(a.r+1)≤255 :=
    Nat.le_trans (Nat.mul_le_mul_right _ le) limit
  have fit (i) (le : i≤q a) : x i≤255 := by
    unfold x
    split
    · omega
    exact upper i le
  have sep (i j : Nat) (lt : i<j) (jc : j≤q a) : x i+a.r<x j := by
    have z := Nat.mul_le_mul_right (a.r+1) lt
    rw [Nat.succ_mul] at z
    have := upper j jc
    unfold x
    split <;> split <;> omega
  have m : Full (q a) a.r a d := ⟨rfl,rfl,h.1,h.2.1⟩
  have e := regularChain m (fun i j ij jc => inj _ _ ij (by omega)) x fit sep
    (q a) (Nat.le_refl _)
  simpa [x,show 0≠q a by omega] using e

private theorem oneBack {b : Row G} (pa : Coin d a) (pb : Coin d b) (le : q b≤q a) :
    ∃ u v, Raw [a,b] (-d) u v ∧ 90+v≤u+32+2*(q a+q b) := by
  obtain ⟨x,y,⟨hx,hy,eq⟩,cost⟩ := pa.2.1.2.1
  rw [pa.1.1,zero_add] at eq
  have := b.fit
  have := b.len
  have hs := pb.2.2
  obtain ⟨eb,low,surplus⟩ := neutral pb
  have path := Raw.cons (a:=a) hx hy eq
    (Raw.cons (a:=b) b.fit (by omega) eb Raw.nil)
  simp only [rightZero,Nat.add_zero] at path
  refine ⟨_,_,path,?_⟩
  omega

theorem reversePath (all : ∀ a∈g, Coin d a) (n : Nat) (room : 2*n≤g.length) :
    ∃ u v, Raw g (mul (-d) n) u v ∧ 45*g.length+v≤u+32*n+2*total q g := by
  induction n generalizing g with
  | zero => simpa [mul] using zeroPath all
  | succ n ih =>
    match g with
    | [] | [_] => simp at room; omega
    | a::b::l =>
      have left := all a (by simp)
      have right := all b (by simp)
      obtain ⟨x,y,tail,budget⟩ := ih (g:=l) (fun u hu => all u (by simp [hu])) (by
        simp only [List.length_cons] at room; omega)
      have head : ∃ u v, Raw [a,b] (-d) u v ∧ 90+v≤u+32+2*(q a+q b) := by
        by_cases le : q b≤q a
        · exact oneBack left right le
        obtain ⟨u,v,p,c⟩ := oneBack right left (by omega)
        have swap {z : G} {i j} (r : Raw [b,a] z i j) : Raw [a,b] z i j := by
          cases r with
          | @cons _ _ _ s _ _ m n' h k e t =>
            cases t with
            | @cons _ _ _ t' _ _ m' n'' h' k' e' rest =>
              have w := Raw.cons h' k' e' (Raw.cons h k e rest)
              rwa [←add_assoc,add_comm t' s,add_assoc,Nat.add_left_comm m' m,Nat.add_left_comm n'' n'] at w
        exact ⟨u,v,swap p,by omega⟩
      obtain ⟨u,v,p,c⟩ := head
      refine ⟨_,_,rawAppend p tail,?_⟩
      change 45*(l.length+1+1)+(v+y)≤u+x+32*(n+1)+2*(q a+(q b+total q l))
      omega

theorem pay (all : ∀ a∈g, Coin d a)
    (inj : ∀ i j, i<j → j≤14 → mul d i≠mul d j)
    (k : Nat) (room : k+84≤total q g) :
    ∃ u v, Raw g (mul d k) u v ∧ 45*g.length+v+32*k≤u+2*total q g := by
  induction g generalizing k with
  | nil => simp [total] at room
  | cons a l ih =>
    have rest : ∀ b∈l, Coin d b := fun b hb => all b (by simp [hb])
    have h := all a (by simp)
    have small := h.2.2
    have eq := endJump h inj
    change k+84≤q a+total q l at room
    by_cases z : k=0
    · subst k
      simpa [mul] using zeroPath all
    by_cases enough : q a≤k
    · obtain ⟨x,y,p,c⟩ := ih rest (k-q a) (by omega)
      have path := Raw.cons (a:=a) (Nat.le_refl _) (Nat.zero_le _) eq p
      rw [←mul_add,Nat.add_sub_of_le enough] at path
      refine ⟨_,_,path,?_⟩
      change 45*(l.length+1)+(0+y)+32*k≤255+x+2*(q a+total q l)
      omega
    have := coinSize rest
    obtain ⟨x,y,p,c⟩ := reversePath rest (q a-k) (by omega)
    have path := Raw.cons (a:=a) (Nat.le_refl _) (Nat.zero_le _) eq p
    have sum : mul d (q a)+mul (-d) (q a-k)=mul d k := by
      rw [show mul d (q a)=mul d k+mul d (q a-k) by
        rw [←mul_add,Nat.add_sub_of_le (by omega)],add_assoc,opposite,rightZero]
    rw [sum] at path
    refine ⟨_,_,path,?_⟩
    change 45*(l.length+1)+(0+y)+32*k≤255+x+2*(q a+total q l)
    omega

#print axioms endJump
#print axioms reversePath
#print axioms pay
end Slope.Reserve
