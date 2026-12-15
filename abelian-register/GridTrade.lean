import GridRows
namespace Slope.Grid
open UniqueSum UniqueSum.Group Reserve
open RegisterLower (rightZero cancel)
variable {G : Type} [Group G] {d : G} {a : Row G} {l b g : List (Row G)}


def Low (d : G) (a : Row G) := width d a≤7
def Rich (d : G) (a : Row G) := Low d a ∧ Exact d a ∧ 5≤width d a

theorem highSize (bd : Bounded d a) (h : High d a) : 8≤width d a := by
  have := h.1
  have bound : 8≤255/(a.r+1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  exact Nat.le_trans bound (Nat.le_trans (basicLevels a) bd.1)

theorem supply (bd : ∀ a∈l, Bounded d a) (low : ∀ a∈l, Low d a) :
    ∃ j, j≤total (width d) l ∧ total (width d) l≤7*l.length ∧ Path l (mul d j) (255*l.length) 0 := by
  induction l with
  | nil => exact ⟨0,by simp [total],by simp [total],.nil⟩
  | cons a l ih =>
    obtain ⟨j,le,sz,p⟩ := ih (fun b h => bd b (by simp [h])) (fun b h => low b (by simp [h]))
    have A := bd a (by simp)
    have B : width d a≤7 := low a (by simp)
    have step : ∃ k, k≤width d a ∧ Step a (mul d k) 255 0 := by
      by_cases near : a.r<255
      · let v := delta (a.f 255) (a.base+a.f 0)
        have mem : Slope.B a v := Or.inr ⟨255,0,⟨by omega,by omega,(delta_spec _ _).symm⟩,by omega⟩
        obtain ⟨k,hk,eq⟩ := A.2 _ mem
        exact ⟨k,hk,by exact ⟨by omega,by omega,(delta_eq _ _ _).mp eq⟩⟩
      have := a.len
      have := a.fit
      exact ⟨0,by omega,⟨by omega,by omega,by
        simpa only [show a.hi=255 by omega,show a.lo=0 by omega,mul,zero_add] using a.eq⟩⟩
    obtain ⟨k,hk,st⟩ := step
    rw [List.length_cons]
    refine ⟨k+j,Nat.add_le_add hk le,?_,?_⟩
    · change width d a+total (width d) l≤_
      omega
    rw [mul_add,show 255*(l.length+1)=255+255*l.length by omega]
    exact .cons st p

theorem refund (inj : Long d) (bd : ∀ a∈l, Bounded d a) (high : ∀ a∈l, High d a)
    (j : Nat) (room : j≤l.length) :
    ∃ u v, Path l (mul (-d) j) u v ∧ 220*l.length+v≤u+24*total (width d) l+29*j ∧ v≤u+j := by
  induction l generalizing j with
  | nil =>
    simp at room
    subst j
    exact ⟨0,0,.nil,by simp [total]⟩
  | cons a l ih =>
    have A := bd a (by simp)
    have B := high a (by simp)
    have := highSize A B
    have := A.1
    have := localPrice a
    have rest := ih (fun b h => bd b (by simp [h])) (fun b h => high b (by simp [h]))
    rw [List.length_cons] at room ⊢
    rw [show total (width d) (a::l)=width d a+total (width d) l by rfl]
    cases j with
    | zero =>
      obtain ⟨u,v,p,c⟩ := rest 0 (by omega)
      have := a.fit
      have := a.len
      have st : Step a 0 a.hi a.lo := ⟨a.fit,by omega,by rw [zero_add,a.eq]⟩
      have t := Path.cons st p
      rw [zero_add] at t
      exact ⟨_,_,t,by omega⟩
    | succ j =>
      obtain ⟨u,v,p,c⟩ := rest j (by omega)
      obtain ⟨x,y,st,cost⟩ := reverse inj A B (k:=1) (by omega) (by omega)
      have t := Path.cons st p
      rw [←mul_add,Nat.add_comm 1 j] at t
      exact ⟨_,_,t,by omega⟩

theorem reverseMany (inj : Long d) (bd : ∀ a∈l, Bounded d a) (high : ∀ a∈l, High d a)
    (j : Nat) (pos : l.length≤j) (room : j≤7*l.length) :
    ∃ u v, Path l (mul (-d) j) u v ∧ 30*l.length+v≤u+31*j := by
  induction l generalizing j with
  | nil =>
    simp at room
    subst j
    exact ⟨0,0,.nil,by simp⟩
  | cons a l ih =>
    rw [List.length_cons] at pos room ⊢
    let k := min 7 (j-l.length)
    have kp : 1≤k := by unfold k; omega
    have ks : k≤7 := Nat.min_le_left _ _
    obtain ⟨u,v,p,c⟩ := ih (fun b h => bd b (by simp [h])) (fun b h => high b (by simp [h]))
      (j-k) (by unfold k; omega) (by unfold k; omega)
    have ha := high a (by simp)
    obtain ⟨x,y,st,cost⟩ := reverse inj (bd a (by simp)) ha kp ks
    have t := Path.cons st p
    rw [←mul_add,Nat.add_sub_of_le (by unfold k; omega)] at t
    have le := Nat.mul_le_mul_right (k-1) ha.1
    rw [Nat.mul_sub,Nat.mul_one,Nat.mul_sub,Nat.mul_one] at le
    rw [Nat.add_mul,Nat.one_mul] at cost
    have := ha.1
    have := Nat.mul_le_mul_left a.r kp
    rw [Nat.mul_one] at this
    exact ⟨_,_,t,by omega⟩

theorem trade (inj : Long d) (bd : ∀ a∈l++g, Bounded d a)
    (low : ∀ a∈l, Low d a) (high : ∀ a∈g, High d a) (order : l.length≤g.length) :
    ∃ u v, Path (l++g) 0 u v ∧
      (220*(l++g).length+v≤u+24*total (width d) (l++g) ∧ 255*l.length+v≤u+g.length ∨
       255*l.length+30*g.length+v≤u+31*total (width d) l) := by
  obtain ⟨j,le,cap,p⟩ := supply (fun a h => bd a (List.mem_append_left _ h)) low
  have bg (a) (h : a∈g) := bd a (List.mem_append_right _ h)
  rw [addTotal,List.length_append]
  by_cases small : j≤g.length
  · obtain ⟨u,v,t,pay⟩ := refund inj bg high j small
    have r := pathAppend p t
    rw [opposite] at r
    exact ⟨_,_,r,Or.inl (by omega)⟩
  obtain ⟨u,v,t,pay⟩ := reverseMany inj bg high j (by omega) (by omega)
  have r := pathAppend p t
  rw [opposite] at r
  exact ⟨_,_,r,Or.inr (by omega)⟩

theorem measure (d : G) (l : List (Row G)) (k : Nat) (h : ∀ a∈l, k≤width d a) :
    k*l.length≤total (width d) l := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    have := ih (fun b m => h b (by simp [m]))
    have := h a (by simp)
    change k*(l.length+1)≤width d a+total (width d) l
    rw [Nat.mul_succ]
    omega

theorem residue (bd : Bounded d a) (nh : ¬High d a) (nr : ¬Rich d a) :
    55≤a.r+3*width d a ∧ 45+width d a≤a.r+3*width d a := by
  have tab : ∀ i : Fin 256, let j := 255/(i.val+1)
    (52≤i.val+3*j ∧ 43≤i.val+2*j ∧
    (31≤i.val → (j≤4 ∨ 8≤j) → 55≤i.val+3*j ∧ 45≤i.val+2*j) ∧
    (j<2 → 55≤i.val+3*j ∧ 45≤i.val+2*j)) := by
    set_option maxRecDepth 8192 in decide
  have h := tab ⟨a.r,by have := a.len; have := a.fit; omega⟩
  dsimp only at h
  have := basicLevels a
  have := bd.1
  unfold High Exact at nh
  unfold Rich Low Exact at nr
  omega

theorem manyHigh {D : Nat} (inj : Long d)
    (bd : ∀ a∈(l++g)++b, Bounded d a)
    (low : ∀ a∈l, Low d a) (high : ∀ a∈g, High d a)
    (rest : ∀ a∈b, ¬Low d a ∧ ¬High d a) (order : l.length≤g.length)
    (valid : Valid ((l++g)++b) D) :
    31*((l++g)++b).length<2*D ∨ 220*((l++g)++b).length≤2*D+24*total (width d) ((l++g)++b) := by
  have bound (a) (ha : a∈l++g) := bd a (List.mem_append_left _ ha)
  obtain ⟨u,v,t,c⟩ := trade inj bound low high order
  obtain ⟨x,y,p,hp⟩ := baseline b
  have z := pathAppend t p
  rw [zero_add] at z
  have charge := valid _ _ z
  have big := measure d g 8 (fun a h => highSize (bound a (List.mem_append_right _ h)) (high a h))
  have small := (supply (fun a h => bound a (List.mem_append_left _ h)) low)
  obtain ⟨_,_,upper,_⟩ := small
  have extra := measure d b 8 (by
    intro a h
    have n := (rest a h).1
    unfold Low at n
    omega)
  have fee : 55*b.length≤total RowN.r b+3*total (width d) b := by
    suffices ∀ r : List (Row G), (∀ a∈r, a∈b) → 55*r.length≤total RowN.r r+3*total (width d) r from
      this b (by simp)
    intro r
    induction r with
    | nil => simp [total]
    | cons a r ih =>
      intro sub
      have m := sub a (by simp)
      have := (residue (bd a (List.mem_append_right _ m)) (rest a m).2 (fun h => (rest a m).1 h.1)).1
      have := ih (fun c h => sub c (by simp [h]))
      change 55*(r.length+1)≤a.r+total RowN.r r+3*(width d a+total (width d) r)
      omega
  simp only [List.length_append,addTotal] at c ⊢
  omega

theorem matched (inj : Long d) (bd : ∀ a∈l++g, Bounded d a)
    (low : ∀ a∈l, Low d a) (high : ∀ a∈g, High d a) (eq : l.length=g.length) :
    ∃ u v, Path (l++g) 0 u v ∧ 127*g.length+v≤u+3*total (width d) (l++g)+2*total (width d) l := by
  obtain ⟨u,v,p,c⟩ := trade inj bd low high (by omega)
  have big := measure d g 8 (fun a h => highSize (bd a (List.mem_append_right _ h)) (high a h))
  obtain ⟨_,_,upper,_⟩ := supply (fun a h => bd a (List.mem_append_left _ h)) low
  refine ⟨u,v,p,?_⟩
  rw [addTotal]
  omega

#print axioms manyHigh
#print axioms matched
end Slope.Grid
