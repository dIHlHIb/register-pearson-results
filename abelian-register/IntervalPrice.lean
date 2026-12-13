import IntervalRows

namespace IntervalRows

def Fee (n s h B : Nat) :=
    ∀ w, s≤w → h-1+B*s ≤ n/(w+1)+B*w

variable {n s g h B m i j : Nat} {l r : List Row}

/-- One unit of reverse displacement can be paid with a single row.
    Unused rows pay for themselves at the local collision rate. -/
theorem refund (all : ∀ f∈l, Filled n f ∧ s≤f n)
    (hs : 0<s) (hh : 0<h) (fee : Fee n s h B) (room : i≤l.length) :
    ∃ x y p, Pick n l x p ∧ Pick n l y (p+i) ∧
      y+(h-1+B*s)*l.length ≤ x+h*i+B*width n l := by
  induction l generalizing i with
  | nil =>
    simp only [List.length_nil,Nat.le_zero] at room
    subst i
    exact ⟨0,0,0,.nil,.nil,by simp⟩
  | cons f l ih =>
    have rest := fun u (hu : u∈l) => all u (by simp [hu])
    obtain ⟨fill,sz⟩ := all f (by simp)
    rw [List.length_cons] at room
    have add : width n (f::l)=f n+width n l := rfl
    cases i with
    | zero =>
      obtain ⟨x,y,p,left,right,hc⟩ := ih rest (Nat.zero_le _)
      obtain ⟨a,b,ha,hb,eq,dist⟩ := neutral fill
      have path := Pick.cons (f:=f) hb right
      rw [←eq] at path
      refine ⟨_,_,_,.cons ha left,path,?_⟩
      have := fee _ sz
      rw [List.length_cons,Nat.mul_succ,add,Nat.mul_add B]
      omega
    | succ i =>
      obtain ⟨x,y,p,left,right,hc⟩ := ih rest (i:=i) (by omega)
      obtain ⟨a,b,ha,hb,eq,dist⟩ := back fill (by omega)
      have path := Pick.cons (f:=f) hb right
      rw [←eq,show f a+1+(p+i)=f a+p+(i+1) by omega] at path
      refine ⟨_,_,_,.cons ha left,path,?_⟩
      have := Nat.mul_le_mul_left B sz
      rw [List.length_cons,Nat.mul_succ,add,Nat.mul_add B,Nat.mul_succ h]
      omega

theorem loose (all : ∀ f∈l, Filled n f ∧ 0<f n) (room : i≤l.length) :
    ∃ x y p, Pick n l x p ∧ Pick n l y (p+i) ∧ y≤x+i := by
  obtain ⟨x,y,p,h,j,u⟩ := refund (s:=1) (h:=1) (B:=0) all (by decide)
    (by decide) (by intro w _; simp) room
  exact ⟨_,_,_,h,j,by simpa [width] using u⟩

theorem cheap (low : ∀ f∈l, f n<s) :
    width n l+l.length≤s*l.length := by
  induction l with
  | nil => simp [width]
  | cons f l ih =>
    have := low f (by simp)
    have prev := ih (fun f hf => low f (by simp [hf]))
    change f n+width n l+(l.length+1)≤s*(l.length+1)
    rw [Nat.mul_succ]
    omega

theorem saving (rect : n+1=g*s) (hg : h≤g) (hp : 0<h)
    (hb : B=s*(g-h)) (ceil : n+1≤h*(s+1)) (low : ∀ f∈l, f n<s) :
    (h-1+B*s)*l.length + h*width n l ≤ n*l.length + B*width n l := by
  suffices step : ∀ w, w<s → h-1+B*s+h*w≤n+B*w by
    induction l with
    | nil => simp [width]
    | cons f l ih =>
      have p := ih (fun x hx => low x (by simp [hx]))
      have := step _ (low f (by simp))
      rw [List.length_cons,Nat.mul_succ,Nat.mul_succ n,
        show width n (f::l)=f n+width n l by rfl,Nat.mul_add h,Nat.mul_add B]
      omega
  intro w hw
  have cap : B+h*s=n+1 := by
    rw [hb,Nat.mul_comm s, Nat.sub_mul,rect]
    have := Nat.mul_le_mul_right s hg
    omega
  rw [Nat.mul_succ] at ceil
  have ok : B≤h := by omega
  have le := Nat.mul_le_mul_left (h-B) (show w+1≤s by omega)
  rw [Nat.mul_succ,Nat.sub_mul,Nat.sub_mul] at le
  have := Nat.mul_le_mul_right w ok
  have := Nat.mul_le_mul_right s ok
  omega

theorem prices (hs : 2≤s) (hg : s+1≤g) (rect : n+1=g*s)
    (ceil : (h-1)*(s+1)≤n ∧ n+1≤h*(s+1)) (hp : 0<h) (up : h≤g)
    (hb : B=s*(g-h)) : Fee n s h B := by
  have form : B+h*s=n+1 := by
    rw [hb,Nat.mul_comm s,Nat.sub_mul,rect]
    have := Nat.mul_le_mul_right s up
    omega
  have hi := ceil.1
  rw [Nat.mul_succ,Nat.sub_mul,Nat.one_mul] at hi
  have len := Nat.mul_le_mul_right s (show 1≤h by omega)
  rw [Nat.one_mul] at len
  have lo : s≤B := by
    by_cases equal : h=g
    · subst h
      rw [hb,Nat.sub_self,Nat.mul_zero] at *
      omega
    have := Nat.mul_le_mul_left s (show 1≤g-h by omega)
    rw [Nat.mul_one] at this
    omega
  intro w hw
  by_cases e : w=s
  · subst w
    have t : h-1 ≤ n/(s+1) := (Nat.le_div_iff_mul_le (by omega)).mpr ceil.1
    omega
  by_cases close : w=s+1
  · subst w
    have lower : s-1≤n/(s+1+1) := by
      rw [Nat.le_div_iff_mul_le (by omega),Nat.mul_succ,Nat.mul_succ,
        Nat.sub_mul,Nat.one_mul]
      have u := Nat.mul_le_mul_right s hg
      rw [Nat.succ_mul] at u
      omega
    rw [Nat.mul_succ B]
    omega
  have hf : h-1 ≤ B+(s-1) := by omega
  have p := Nat.mul_le_mul_left B (show s+2≤w by omega)
  rw [Nat.mul_succ,Nat.mul_succ] at p
  have hn : 0≤n/(w+1) := Nat.zero_le _
  omega
#print axioms refund
#print axioms saving
#print axioms prices
end IntervalRows
