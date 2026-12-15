import GridTrade
namespace Slope.Grid
open UniqueSum UniqueSum.Group Reserve
open RegisterLower (rightZero cancel)
variable {G : Type} [Group G] {d : G} {a : Row G} {l b g : List (Row G)}

variable {J : Nat}

def waste (a : Row G) := if 224≤a.r then 31 else 0
def bonus (a : Row G) := 31-a.r

/-- Three distinct labels inside a segment of length r+2 make
    at least two units available for a reverse displacement. -/
theorem double (small : a.r≤30) (cap : Fits d a J) :
    ∃ m x y, 2≤m ∧ m<J ∧ x≤255 ∧ y≤255 ∧ y≤x+a.r+2 ∧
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
  have limit : z≤62 := by unfold z; omega
  have point (x : Nat) (hx : x≤62) :
      ∃ j, 0<j ∧ j≤J ∧ a.f 255=mul d j+(a.base+a.f x) := by
    let u := delta (a.f 255) (a.base+a.f x)
    have mem : B a u := Or.inr ⟨255,x,⟨by omega,by omega,(delta_spec _ _).symm⟩,by omega⟩
    obtain ⟨j,hj,ej⟩ := cap _ mem
    have hit := (delta_eq _ _ _).mp ej
    have nz : 0<j := by
      by_cases h : j=0
      · rw [h] at hit
        exact False.elim (a.peak 255 x (by omega) (by omega) (by simpa [mul,zero_add] using hit))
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

theorem budget (b : List (Row G)) (r : total RowN.r b≤31*b.length) :
    total waste b≤total bonus b := by
  suffices 31*b.length+total waste b≤total bonus b+total RowN.r b by omega
  clear r
  induction b with
  | nil => simp [total]
  | cons a b ih =>
    change 31*(b.length+1)+(waste a+total waste b)≤bonus a+total bonus b+(a.r+total RowN.r b)
    rw [waste,bonus]
    split <;> omega

theorem draw (seed : Nat) (big : 2≤J) (caps : ∀ a∈b, Fits d a J) :
    ∃ j u v, Raw b (mul (-d) j) u v ∧ j+2≤b.length+min seed (total bonus b)+J ∧
      31*b.length+min seed (total bonus b)+v≤u+total waste b+
        32*min j (b.length+min seed (total bonus b)) := by
  induction b with
  | nil => exact ⟨0,0,0,.nil,by simp [total]; omega,by simp [total]⟩
  | cons a b ih =>
    obtain ⟨j,u,v,t,top,c⟩ := ih (fun x h => caps x (by simp [h]))
    have cap := caps a (by simp)
    rw [List.length_cons,show total bonus (a::b)=bonus a+total bonus b from rfl,
      show total waste (a::b)=waste a+total waste b from rfl]
    have stay := Raw.cons (a:=a) (x:=0) (y:=0) (d:=0) (by decide) (by decide)
      (zero_add _).symm t
    rw [zero_add] at stay
    by_cases enough : b.length+1+min seed (bonus a+total bonus b)≤j
    · exact ⟨_,_,_,stay,by omega,by omega⟩
    by_cases extra : min seed (total bonus b)<min seed (bonus a+total bonus b)
    · rw [bonus] at extra enough ⊢
      obtain ⟨m,x,y,lo,hi,hx,hy,dist,eq⟩ := double (by omega) cap
      have p := Raw.cons (a:=a) hx hy eq t
      rw [←mul_add] at p
      exact ⟨_,_,_,p,by omega,by omega⟩
    by_cases huge : 224≤a.r
    · rw [waste,if_pos huge]
      exact ⟨_,_,_,stay,by omega,by omega⟩
    by_cases flat : a.f 31=a.f 0
    · have p := Raw.cons (a:=a) (x:=31) (y:=0) (d:=0) (by decide) (by decide)
        (flat.trans (zero_add _).symm) t
      rw [zero_add] at p
      exact ⟨_,_,_,p,by omega,by omega⟩
    obtain ⟨m,x,y,lo,hi,hx,hy,dist,eq⟩ := jump (by omega) flat cap
    have p := Raw.cons (a:=a) (by omega : x≤255) (by omega : y≤255) eq t
    rw [←mul_add] at p
    exact ⟨_,_,_,p,by omega,by omega⟩

#print axioms double
#print axioms draw
end Slope.Grid
