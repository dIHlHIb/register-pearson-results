import TwinOuter
namespace RegisterLimit
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero cancel)
open Slope (mul mul_add cancelR delta delta_spec delta_eq)
variable {G : Type} [Group G] {S : G → Prop} {u j k : Nat} {g x y : G}
variable {r l w : List (Nat → G)} {N E n D : Nat} {f : Nat → G}
variable {q : G → Int} {a b Z U z : Int} {t c m d L K : Nat}
variable {J P V X : Nat}
variable {B : Nat}
variable {p v : List (Nat → G)} {C M : Nat}

theorem boundedRun (kill : Kills G E) (n : Nat) (len : l.length≤n)
    (cap : r.length≤B) (size : r.length*r.length≤1600*card (bank N r)) :
    ∃ l' r', (l++r).Perm (l'++r') ∧ r'.length≤B ∧ (Ready N E l' r' ∨ r'.length=B) ∧
      r'.length*r'.length≤1600*card (bank N r') := by
  classical
  induction n using Nat.strongRecOn generalizing l r with
  | ind n ih =>
    by_cases endNow : r.length=B
    · exact ⟨l,r,.refl _,cap,.inr endNow,size⟩
    obtain ⟨u,hu,v,g⟩ := scaleChoice (bankPositive N r)
    by_cases more : ∃ f∈l, ∃ i, i≤N ∧ u≤8*loss (bank N r) (value f i)
    · obtain ⟨f,hf,i,hi,b⟩ := more
      have le := List.length_pos_of_mem hf
      have e := growBank hi r f
      have j := bankCap hu v size (w:=card (bank N (f::r))) (by omega)
      obtain ⟨l',r',perm,m⟩ := ih (n-1) (by omega) (l:=l.erase f) (r:=f::r)
        (by rw [List.length_erase_of_mem hf];omega) (by rw [List.length_cons];omega) (by rw [List.length_cons];exact j)
      have a := (List.perm_cons_erase hf).append_right r
      rw [List.cons_append] at a
      exact ⟨_,_,a.trans (List.perm_middle.symm.trans perm),m⟩
    have small (x : G) (e : alphabet N l x) : loss (bank N r) x≤(u-1)/8 := by
      rcases e with rfl|⟨f,hf,i,hi,e⟩
      · simp [loss,commonZero]
      have t : ¬ u≤8*loss (bank N r) (value f i) := fun j => more ⟨_,hf,_,hi,j⟩
      rcases e with rfl|rfl
      · omega
      rw [loss,commonOpp];unfold loss at t;omega
    obtain ⟨c,t⟩ := nearBall small (bankPositive N r) (bankEdge hu g) v
    obtain ⟨q,b,h⟩ := axisCorrection (letters N l) hu c kill
    have := bound (bank N r)
    exact ⟨l,r,.refl _,cap,.inl ⟨by omega,q,b,u,h,t⟩,size⟩


theorem bankShort (s : ∀ x, alphabet N p x → loss (bank N w) x≤C)
    (perm : p.Perm (l++r)) (g : 2*(r.length*C)≤card (bank N w)) :
    card (bank N r)≤2*card (bank N w) := by
  let T := bank N w
  have mem (x : G) (a : bank N r x) :
      card T-r.length*C≤common T x := by
    obtain ⟨i,h⟩ := a
    have bound : ∀ f∈r, ∀ j, j≤N → alphabet N p (value f j) := by
      intro f hf j hj
      exact .inr ⟨f,perm.mem_iff.mpr (List.mem_append.mpr (Or.inr hf)),_,hj,.inl rfl⟩
    have z : Ball (alphabet N p) r.length x := by
      clear perm g
      induction h with
      | nil => exact .zero
      | @cons f l y i x hy _ ih =>
        exact .cons (bound f (by simp) y hy) (ih (fun f a => bound f (by simp [a])))
    have := ballLoss z s
    change card (bank N w)-r.length*C≤common (bank N w) x
    unfold loss at this;omega
  have a := Nat.le_trans (weightLE _ _ _ mem) (doubleCount _ _)
  have u := Nat.mul_le_mul_left (card (bank N r)) (show card T ≤
    (card T-r.length*C)+(card T-r.length*C) by unfold T;omega)
  rw [Nat.mul_add] at u
  have j : card (bank N r)*card T≤(card T+card T)*card T := by
    rw [Nat.add_mul];omega
  have := Nat.le_of_mul_le_mul_right j (bankPositive _ _)
  unfold T at *;omega

#print axioms bankShort
theorem largeCap (c : 0<C) (big : 25600*(C*C)<M) :
    ∃ a, 2*(a*C)≤M ∧ 3200*M<a*a := by
  let a := M/(2*C)
  have e := Nat.div_add_mod M (2*C)
  have f := Nat.mod_lt M (show 0<2*C by omega)
  rw [Nat.mul_assoc 2, Nat.mul_comm C] at e
  change 2*(a*C)+_=_ at e
  have b := Nat.mul_le_mul_left C c
  rw [Nat.mul_one] at b
  have s : 2*M≤5*(a*C) := by omega
  refine ⟨a,by omega,?_⟩
  have t : 25*(C*C)*(3200*M) < 25*(C*C)*(a*a) := calc
    _ = 40000*(C*C)*(2*M) := by rw [show 40000=25*1600 by decide, show 3200=1600*2 by decide];ac_rfl
    _ < 2*M*(2*M) := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    _ ≤ 5*(a*C)*(5*(a*C)) := Nat.mul_le_mul s s
    _ = _ := by rw [show 25=5*5 by decide];ac_rfl
  exact Nat.lt_of_mul_lt_mul_left t

theorem secondBank (cp : 0<C) (first : Deep N C w)
    (small : ∀ x, alphabet N p x → loss (bank N w) x≤C)
    (kill : Kills G E) : ∃ l r, p.Perm (l++r) ∧ Ready N E l r ∧
      2*(r.length*C)≤card (bank N w) := by
  obtain ⟨a,h,j⟩ := largeCap cp first.1
  obtain ⟨l,r,perm,u,m,s⟩ := boundedRun kill _ (Nat.le_refl p.length)
    (r:=[]) (Nat.zero_le a) (N:=N) (by simp)
  rw [List.append_nil] at perm
  have z := Nat.mul_le_mul_right C u
  have fit : 2*(r.length*C)≤card (bank N w) := by omega
  have := bankShort small perm fit
  refine ⟨l,r,perm,?_,fit⟩
  rcases m with e|e
  · exact e
  rw [e] at s;omega
#print axioms secondBank
end RegisterLimit
