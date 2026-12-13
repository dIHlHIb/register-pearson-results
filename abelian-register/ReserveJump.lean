import ReserveLift

namespace Slope.Reserve
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero cancel)
variable {G : Type} [Group G] {d : G} {a : Row G} {J : Nat}

theorem flip {p v z : G} {j i : Nat} (le : i≤j)
    (eq : mul d i+(z+p)=mul d j+(z+v)) :
    v=mul (-d) (j-i)+p := by
  have e : p=mul d (j-i)+v := by
    apply cancel z
    apply cancel (mul d i)
    rw [eq,add_comm z (mul d (j-i)+v),add_assoc (mul d (j-i)),add_comm v z,
      ←add_assoc (mul d i),←mul_add,Nat.add_sub_of_le le]
  rw [e,←add_assoc,add_comm (mul (-d) _),opposite,zero_add]

/-- Only the first 32 entries of the exceptional table are probed.
    Compare them to the same right endpoint to cancel the base. -/
theorem jump (small : a.r≤223) (changed : a.f 31≠a.f 0)
    (cap : ∀ x, B a x → ∃ i, i≤J ∧ x=mul d i) :
    ∃ m x y, 1≤m ∧ m<J ∧ x≤31 ∧ y≤31 ∧ y≤x+1 ∧
      a.f x=mul (-d) m+a.f y := by
  obtain ⟨i,ne,least⟩ := RegisterLower.least (fun i => a.f i≠a.f 0) 31 changed
  have big := least 31 changed
  have pos : 0<i := Nat.pos_of_ne_zero (by intro zi; exact ne (by rw [zi]))
  have diff : a.f i≠a.f (i-1) := by
    intro eq
    have := least (i-1) (fun e => ne (eq.trans e))
    omega
  have point (x : Nat) (hx : x≤31) :
      ∃ j, 0<j ∧ j≤J ∧ a.f 255=mul d j+(a.base+a.f x) := by
    let u := delta (a.f 255) (a.base+a.f x)
    have mem : B a u := Or.inr ⟨255,x,⟨by omega,by omega,(delta_spec _ _).symm⟩,by omega⟩
    obtain ⟨j,hj,ej⟩ := cap _ mem
    have hit := (delta_eq _ _ _).mp ej
    have nz : 0<j := by
      by_cases z : j=0
      · rw [z] at hit
        exact False.elim (a.peak 255 x (by omega) (by omega) (by simpa [mul,zero_add] using hit))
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

noncomputable def toll (p : Bool) (a : Row G) :=
  if p then 45+(if 224≤a.r then 181 else 0)-2*q a else 31

def origin (p : Bool) (a : Row G) := if p then a.base else 0

/-- A large displacement may leave too short a prefix. In that case
    keep the original peak for every nonzero base, so they still cancel. -/
theorem alternatives (p : Bool) (limit : p=false → a.r≤223)
    (cap : ∀ x, B a x → ∃ i, i≤J ∧ x=mul d i) :
    (∃ x y, x≤255 ∧ y≤255 ∧ a.f x=origin p a+a.f y ∧ y+toll p a≤x) ∨
    (origin p a=0 ∧ toll p a≤31 ∧ ∃ m x y, 1≤m ∧ m<J ∧ x≤31 ∧ y≤31 ∧
      y≤x+1 ∧ a.f x=mul (-d) m+a.f y) := by
  have := a.fit
  have := a.len
  suffices alt : (origin p a=a.base ∧ toll p a≤a.r) ∨
      (origin p a=0 ∧ toll p a≤31 ∧ a.r≤223) by
    rcases alt with ⟨b,c⟩|⟨b,c,e⟩
    · exact Or.inl ⟨a.hi,a.lo,a.fit,by omega,by rw [b,a.eq],by omega⟩
    by_cases flat : a.f 31=a.f 0
    · exact Or.inl ⟨31,0,by decide,by decide,by rw [b,zero_add,flat],by omega⟩
    exact Or.inr ⟨b,c,jump e flat cap⟩
  cases p with
  | false => exact Or.inr ⟨rfl,by simp [toll],limit rfl⟩
  | true =>
    have lo := basicLevels a
    have tab : ∀ i : Fin 256, let q := 255/(i.val+1)
        (224≤i.val → 226≤i.val+2*q) ∧
        (i.val<224 → 45≤i.val+2*q ∨ (8≤q ∧ 43≤i.val+2*q)) := by
      set_option maxRecDepth 8192 in decide
    have tt := tab ⟨a.r,by omega⟩
    change (224≤a.r → 226≤a.r+2*(255/(a.r+1))) ∧
      (a.r<224 → 45≤a.r+2*(255/(a.r+1)) ∨
        (8≤255/(a.r+1) ∧ 43≤a.r+2*(255/(a.r+1)))) at tt
    simp only [origin,toll,if_true]
    split
    · exact Or.inl ⟨True.intro,by omega⟩
    by_cases high : 45≤a.r+2*q a
    · exact Or.inl ⟨True.intro,by omega⟩
    exact Or.inr ⟨peakAll (by omega) (by omega),by omega,by omega⟩

#print axioms jump
#print axioms alternatives
end Slope.Reserve
