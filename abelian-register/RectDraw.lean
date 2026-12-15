import RectTrade
namespace Slope.Rectangle
open UniqueSum UniqueSum.Group Reserve Grid
open RegisterLower (rightZero cancel)
variable {N s t D M : Nat} {G : Type} [Group G] {d : G}
    {a : RowN N G} {l c f h g b e : List (RowN N G)}

variable {J : Nat}

theorem jumpOne (small : a.r+s<N) (changed : a.f s≠a.f 0)
    (cap : ∀ x, B a x → ∃ i, i≤J ∧ x=mul d i) :
    ∃ m x y, 1≤m ∧ m<J ∧ x≤s ∧ y≤s ∧ y≤x+1 ∧
      a.f x=mul (-d) m+a.f y := by
  obtain ⟨i,ne,least⟩ := RegisterLower.least (fun i => a.f i≠a.f 0) s changed
  have big := least s changed
  have pos : 0<i := Nat.pos_of_ne_zero (by intro zi; exact ne (by rw [zi]))
  have diff : a.f i≠a.f (i-1) := by
    intro eq
    have := least (i-1) (fun e => ne (eq.trans e))
    omega
  have point (x : Nat) (hx : x≤s) :
      ∃ j, 0<j ∧ j≤J ∧ a.f N=mul d j+(a.base+a.f x) := by
    let u := delta (a.f N) (a.base+a.f x)
    have mem : B a u := Or.inr ⟨N,x,⟨by omega,by omega,(delta_spec _ _).symm⟩,by omega⟩
    obtain ⟨j,hj,ej⟩ := cap _ mem
    have hit := (delta_eq _ _ _).mp ej
    have nz : 0<j := by
      by_cases z : j=0
      · rw [z] at hit
        exact False.elim (a.peak N x (by omega) (by omega) (by simpa [mul,zero_add] using hit))
      omega
    exact ⟨j,nz,hj,hit⟩
  obtain ⟨u,pu,ju,eu⟩ := point i big
  obtain ⟨v,pv,jv,ev⟩ := point (i-1) (by omega)
  have eq := eu.symm.trans ev
  have dist : u≠v := by
    intro e
    rw [e] at eq
    exact diff (cancel _ _ _ (cancel _ _ _ eq))
  by_cases dir : u<v
  · exact ⟨v-u,i-1,i,by omega,by omega,by omega,by omega,by omega,flip (by omega) eq⟩
  exact ⟨u-v,i,i-1,by omega,by omega,by omega,by omega,by omega,flip (by omega) eq.symm⟩


theorem jumpTwo (wide : 3*s≤N) (small : a.r<s) (cap : Fits d a J) :
    ∃ m x y, 2≤m ∧ m<J ∧ x≤N ∧ y≤N ∧ y≤x+a.r+2 ∧
      a.f x=mul (-d) m+a.f y := by
  have changed := a.sep (a.r+1) 0 (by omega) (by omega)
  obtain ⟨i,ne,least⟩ := RegisterLower.least (fun i => a.f i≠a.f 0) _ changed
  have big := least _ changed
  have pos : 0<i := Nat.pos_of_ne_zero (by intro zi; exact ne (by rw [zi]))
  have diff : a.f i≠a.f (i-1) := by
    intro eq
    have := least (i-1) (fun e => ne (eq.trans e))
    omega
  let z := i+a.r+1
  have limit : z≤2*s := by unfold z; omega
  have point (x : Nat) (hx : x≤2*s) :
      ∃ j, 0<j ∧ j≤J ∧ a.f N=mul d j+(a.base+a.f x) := by
    let u := delta (a.f N) (a.base+a.f x)
    have mem : B a u := Or.inr ⟨N,x,⟨by omega,by omega,(delta_spec _ _).symm⟩,by omega⟩
    obtain ⟨j,hj,ej⟩ := cap _ mem
    have hit := (delta_eq _ _ _).mp ej
    have nz : 0<j := by
      by_cases h : j=0
      · rw [h] at hit
        exact False.elim (a.peak N x (by omega) (by omega) (by simpa [mul,zero_add] using hit))
      omega
    exact ⟨j,nz,hj,hit⟩
  obtain ⟨u,pu,ju,eu⟩ := point i (by omega)
  obtain ⟨v,pv,jv,ev⟩ := point (i-1) (by omega)
  obtain ⟨w,pw,jw,ew⟩ := point z limit
  have uv : u≠v := by
    intro eq
    rw [eq] at eu
    exact diff (cancel _ _ _ (cancel _ _ _ (eu.symm.trans ev)))
  have wu : w≠u := by
    intro eq
    rw [eq] at ew
    exact a.sep z i (by omega) (by unfold z; omega)
      (cancel _ _ _ (cancel _ _ _ (ew.symm.trans eu)))
  have wv : w≠v := by
    intro eq
    rw [eq] at ew
    exact a.sep z (i-1) (by omega) (by unfold z; omega)
      (cancel _ _ _ (cancel _ _ _ (ew.symm.trans ev)))
  have cases : u+2≤v ∨ v+2≤u ∨ u+2≤w ∨ w+2≤u ∨ v+2≤w ∨ w+2≤v := by omega
  have := show z=i+a.r+1 from rfl
  rcases cases with h|h|h|h|h|h
  · exact ⟨v-u,i-1,i,by omega,by omega,by omega,by omega,by omega,flip (by omega) (eu.symm.trans ev)⟩
  · exact ⟨u-v,i,i-1,by omega,by omega,by omega,by omega,by omega,flip (by omega) (ev.symm.trans eu)⟩
  · exact ⟨w-u,z,i,by omega,by omega,by omega,by omega,by omega,flip (by omega) (eu.symm.trans ew)⟩
  · exact ⟨u-w,i,z,by omega,by omega,by omega,by omega,by omega,flip (by omega) (ew.symm.trans eu)⟩
  · exact ⟨w-v,z,i-1,by omega,by omega,by omega,by omega,by omega,flip (by omega) (ev.symm.trans ew)⟩
  · exact ⟨v-w,i-1,z,by omega,by omega,by omega,by omega,by omega,flip (by omega) (ew.symm.trans ev)⟩


def waste (s : Nat) (a : RowN N G) := if N≤a.r+s then s else 0
def bonus (s : Nat) (a : RowN N G) := s-a.r

theorem budget (wide : 3*s≤N) (r : total RowN.r b≤s*b.length) :
    total (waste s) b≤total (bonus s) b := by
  suffices s*b.length+total (waste s) b≤total (bonus s) b+total RowN.r b by omega
  clear r
  induction b with
  | nil => simp [total]
  | cons a b ih =>
    change s*(b.length+1)+(waste s a+total (waste s) b)≤bonus s a+total (bonus s) b+(a.r+total RowN.r b)
    rw [Nat.mul_succ,waste,bonus]
    split <;> omega

def Can (d : G) (s J : Nat) (a : RowN N G) :=
  Fits d a J ∨ (waste s a=0 ∧
    ∃ x y, x≤N ∧ y≤N ∧ y≤x+1 ∧ a.f x= -d+a.f y)

theorem draw (seed : Nat) (large : 4≤s) (wide : 3*s≤N) (big : 2≤J)
    (caps : ∀ a∈b, Can d s J a) (plus : 0<seed → ∀ a∈b, Fits d a J) :
    ∃ j u v, Raw b (mul (-d) j) u v ∧ j+2≤b.length+min seed (total (bonus s) b)+J ∧
      s*b.length+min seed (total (bonus s) b)+v≤u+total (waste s) b+
        (s+1)*min j (b.length+min seed (total (bonus s) b)) := by
  induction b with
  | nil => exact ⟨0,0,0,.nil,by simp [total]; omega,by simp [total]⟩
  | cons a b ih =>
    obtain ⟨j,u,v,t,top,c⟩ := ih (fun x h => caps x (by simp [h])) (fun p x h => plus p x (by simp [h]))
    let v0 := min seed (total (bonus s) b)
    let v1 := min seed (bonus s a+total (bonus s) b)
    let z := min j (b.length+v0)
    change j+2≤b.length+v0+J at top
    change s*b.length+v0+v≤u+total (waste s) b+(s+1)*z at c
    simp only [List.length_cons,show total (bonus s) (a::b)=bonus s a+total (bonus s) b from rfl,
      show total (waste s) (a::b)=waste s a+total (waste s) b from rfl,Nat.mul_succ s b.length]
    change ∃ k x y, Raw (a::b) (mul (-d) k) x y ∧ k+2≤b.length+1+v1+J ∧
      s*b.length+s+v1+y≤x+(waste s a+total (waste s) b)+(s+1)*min k (b.length+1+v1)
    have vlow : v0≤v1 := by unfold v0 v1; omega
    have vup : v1≤v0+s := by unfold v0 v1 bonus; omega
    have z1 : z≤j ∧ z≤b.length+v0 := ⟨Nat.min_le_left _ _,Nat.min_le_right _ _⟩
    have pay (k r : Nat) (fit : z+r≤min k (b.length+1+v1)) :
        (s+1)*z+(s+1)*r≤(s+1)*min k (b.length+1+v1) := by
      rw [←Nat.mul_add]
      exact Nat.mul_le_mul_left _ fit
    have stay := Raw.cons (a:=a) (x:=0) (y:=0) (d:=0) (Nat.zero_le _) (Nat.zero_le _)
      (zero_add _).symm t
    rw [zero_add] at stay
    by_cases enough : b.length+1+v1≤j
    · by_cases extra : v0<v1
      · have p := pay j 2 (by omega)
        rw [Nat.mul_two] at p
        exact ⟨_,_,_,stay,by omega,by omega⟩
      have p := pay j 1 (by omega)
      rw [Nat.mul_one] at p
      exact ⟨_,_,_,stay,by omega,by omega⟩
    by_cases extra : v0<v1
    · have sm : a.r<s := by unfold v0 v1 bonus at extra; omega
      obtain ⟨m,x,y,lo,hi,hx,hy,dist,eq⟩ := jumpTwo wide sm (plus (by unfold v1 at extra; omega) a (by simp))
      have p := Raw.cons (a:=a) hx hy eq t
      rw [←mul_add] at p
      have h := pay (m+j) 2 (by omega)
      rw [Nat.mul_two] at h
      have vup' : v1+a.r≤v0+s := by unfold v0 v1 bonus; omega
      exact ⟨_,_,_,p,by omega,by omega⟩
    have no := Nat.mul_le_mul_left (s+1) (by omega : z≤min j (b.length+1+v1))
    by_cases huge : N≤a.r+s
    · rw [waste,if_pos huge]
      exact ⟨_,_,_,stay,by omega,by omega⟩
    by_cases flat : a.f s=a.f 0
    · have p := Raw.cons (a:=a) (x:=s) (y:=0) (d:=0) (by omega) (by omega)
        (flat.trans (zero_add _).symm) t
      rw [zero_add] at p
      exact ⟨_,_,_,p,by omega,by omega⟩
    have alt : ∃ m x y, 1≤m ∧ m<J ∧ x≤N ∧ y≤N ∧ y≤x+1 ∧ a.f x=mul (-d) m+a.f y := by
      rcases caps a (by simp) with fit|⟨_,x,y,hx,hy,e,c⟩
      · obtain ⟨m,x,y,lo,hi,hx,hy,dist,eq⟩ := jumpOne (by omega) flat fit
        exact ⟨m,x,y,lo,hi,by omega,by omega,dist,eq⟩
      exact ⟨1,x,y,by omega,by omega,hx,hy,e,by simpa [mul,rightZero] using c⟩
    obtain ⟨m,x,y,lo,hi,hx,hy,dist,eq⟩ := alt
    have p := Raw.cons (a:=a) hx hy eq t
    rw [←mul_add] at p
    have h := pay (m+j) 1 (by omega)
    rw [Nat.mul_one] at h
    exact ⟨_,_,_,p,by omega,by omega⟩

#print axioms draw
end Slope.Rectangle
