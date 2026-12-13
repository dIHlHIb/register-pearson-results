import ReservePay

namespace Slope.Reserve
open UniqueSum UniqueSum.Group
variable {G : Type} [Group G] {d : G} {g : List (Row G)}

private theorem reorder {r : List (Row G)} {u v : Nat} {z : G}
    (perm : g.Perm r) (p : Raw g z u v) : Raw r z u v := by
  induction perm generalizing u v z with
  | nil => exact p
  | cons f _ ih =>
    cases p with
    | cons a b e h => exact .cons a b e (ih h)
  | swap f h l =>
    cases p with
    | @cons _ _ _ m _ _ x y a b e t =>
      cases t with
      | @cons _ _ _ m' _ _ x' y' a' b' e' t' =>
        rw [←add_assoc,add_comm m m',add_assoc,Nat.add_left_comm x x',Nat.add_left_comm y y']
        exact .cons a' b' e' (.cons a b e t')
  | trans _ _ ih jh => exact jh (ih p)

private theorem part {a : Row G} (row : Coin d a)
    (inj : ∀ i j, i<j → j≤14 → mul d i≠mul d j)
    (k : Nat) (pos : 0<k) (le : k<q a) :
    ∃ x, x≤255 ∧ a.f x=mul d k+a.f 0 ∧ 45+32*k≤x+2*q a+30 := by
  have qc := row.2.2
  have rad := (neutral row).2
  by_cases peak : a.r=31
  · have z : Full 7 31 a d := ⟨peak,by omega,row.1,row.2.1⟩
    refine ⟨32*k+31,by omega,?_,by omega⟩
    rw [fullTable (by decide) (by decide) inj z _ (by omega),
      show (32*k+31)/(31+1)=k by omega]
  have full : Full (q a) a.r a d := ⟨rfl,rfl,row.1,row.2.1⟩
  have h := regularChain full (fun i j u v => inj i j u (by omega))
    (fun i => i*(a.r+1)) (fun _ hj => sampleFit row.1 hj)
    (by
      intro i j ij _
      have := Nat.mul_le_mul_right (a.r+1) ij
      rw [Nat.succ_mul] at this
      dsimp only
      omega) k (by omega)
  refine ⟨_,sampleFit row.1 (Nat.le_of_lt le),by simpa using h,?_⟩
  have := Nat.mul_le_mul_left k (show 32+1+2*(7-q a)≤a.r+1 by omega)
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_one,Nat.mul_comm k 32] at this
  have one := Nat.mul_le_mul_right (2*(7-q a)) pos
  rw [Nat.one_mul] at one
  omega

theorem shortPay (all : ∀ a∈g, Coin d a)
    (inj : ∀ i j, i<j → j≤14 → mul d i≠mul d j)
    (k : Nat) (room : k≤total q g) :
    ∃ u v, Raw g (mul d k) u v ∧ 45*g.length+v+32*k≤u+2*total q g+30 := by
  induction g generalizing k with
  | nil =>
    simp [total] at room
    subst k
    exact ⟨0,0,.nil,by simp⟩
  | cons a l ih =>
    have rest : ∀ b∈l, Coin d b := fun b hb => all b (by simp [hb])
    have h := all a (by simp)
    have small := h.2.2
    change k≤q a+total q l at room
    by_cases z : k=0
    · subst k
      obtain ⟨u,v,p,c⟩ := zeroPath all
      exact ⟨u,v,p,by omega⟩
    by_cases enough : q a≤k
    · obtain ⟨x,y,p,c⟩ := ih rest (k-q a) (by omega)
      have path := Raw.cons (a:=a) (Nat.le_refl _) (Nat.zero_le _) (endJump h inj) p
      rw [←mul_add,Nat.add_sub_of_le enough] at path
      refine ⟨_,_,path,?_⟩
      change 45*(l.length+1)+(0+y)+32*k≤255+x+2*(q a+total q l)+30
      omega
    obtain ⟨x,fit,eq,charge⟩ := part h inj k (by omega) (by omega)
    obtain ⟨u,v,p,c⟩ := zeroPath rest
    have path := Raw.cons (a:=a) fit (Nat.zero_le _) eq p
    rw [RegisterLower.rightZero] at path
    refine ⟨_,_,path,?_⟩
    change 45*(l.length+1)+(0+v)+32*k≤x+u+2*(q a+total q l)+30
    omega

def Ready (g : List (Row G)) (n : Nat) :=
  n≤total q g ∧ 84≤total q g ∧ (n+84≤total q g ∨ (90≤total q g ∧ ∃ a∈g, q a≤6))

theorem flex (all : ∀ a∈g, Coin d a)
    (inj : ∀ i j, i<j → j≤14 → mul d i≠mul d j)
    {n : Nat} (ok : Ready g n) (k : Nat) (room : k≤n) :
    ∃ u v, Raw g (mul d k) u v ∧ 45*g.length+v+32*k≤u+2*total q g := by
  obtain ⟨size,high,h⟩ := ok
  by_cases plenty : k+84≤total q g
  · exact pay all inj k plenty
  obtain ⟨_,a,ha,small⟩ := h.resolve_left (by omega)
  obtain ⟨l,p⟩ := expose ha
  have len := p.length_eq
  have eq := totalPerm q p
  rw [List.length_cons] at len
  change total q g=q a+total q l at eq
  have rest (b) (hb : b∈l) := all b (p.mem_iff.mpr (by simp [hb]))
  obtain ⟨x,y,t,c⟩ := shortPay rest inj (k-q a) (by omega)
  have path := Raw.cons (a:=a) (Nat.le_refl _) (Nat.zero_le _) (endJump (all a ha) inj) t
  rw [←mul_add,Nat.add_sub_of_le (by omega)] at path
  exact ⟨_,_,reorder p.symm path,by omega⟩

#print axioms shortPay
#print axioms flex
end Slope.Reserve
