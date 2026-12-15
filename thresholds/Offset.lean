import Slim
namespace GridCost
variable {w : Nat}
variable {A B t i j k a b u v : Nat}
variable {E : Nat → Nat → Prop}

theorem gap (u : i<j) (h : t≤w+b+i) :
    i*(b+1)+(t-w)+1 < j*(b+1)+j := by
  have := Nat.mul_le_mul_right (b+1) u
  rw [Nat.succ_mul] at this; omega

def leanStripe (w a b t k : Nat) :=
  t-(w+b)≤k ∧ k<min t (w+a) ∧
    ∃ i, i≤a ∧ ((i=0 ∧ seed a b≤t) ∨ (w+i≤t ∧ w-seed a b+(i*(b+1)+i)≤k)) ∧
      k≤i*(b+1)+(t-seed a b)

def point (w a b t i : Nat) := min (min t (w+a)-1) (i*(b+1)+(t-seed a b))

theorem pointRange (room : seed a b≤w)
    (u : i≤a) (v : w+i≤t) (z : t≤w+b+i) :
    w-seed a b+(i*(b+1)+i) ≤ point w a b t i ∧ point w a b t i < min t (w+a) ∧
    t-(w+b)≤point w a b t i := by
  have p := Nat.mul_le_mul_right (b+1) u
  rw [Nat.mul_add a b,Nat.mul_one] at p
  unfold point seed at *; omega

theorem jump (room : seed a b ≤ w) (wt : w≤t) (ij : i<j) (h : t≤w+b+i) :
    i*(b+1)+(t-seed a b)+1 < w-seed a b+(j*(b+1)+j) := by
  have := gap ij h
  omega

theorem pointEnd (room : seed a b≤w)
    (u : i≤a) (v : w+i≤t) (z : t≤w+b+i) :
    ends (leanStripe w a b t) (point w a b t i) := by
  obtain ⟨r,l,p⟩ := pointRange room u v z
  refine ⟨⟨p,l,i,u,.inr ⟨v,r⟩,by unfold point;omega⟩,?_⟩
  rintro ⟨_,h,j,_,x,y⟩
  rcases Nat.lt_or_ge i j with e|e
  · have := jump room (by omega : w≤t) e z;unfold point at *;omega
  have := Nat.mul_le_mul_right (b+1) e
  unfold point at *;omega

theorem points (room : seed a b≤w) (wt : w≤t) :
    min (t-w) a+1-(t-(w+b)) ≤ cnt t (ends (leanStripe w a b t)) := by
  let m := min (t-w) a+1-(t-(w+b))
  let F (i) := i + (t-(w+b))
  let T (i) := point w a b t (F i)
  have good (i) (l : i<m) : F i≤a ∧ w+F i≤t ∧ t≤w+b+F i := by
    unfold m at l;unfold F; omega
  have lo (i) (l : i<m) := pointRange room (good i l).1 (good i l).2.1 (good i l).2.2
  have e (i) (l : i<m) := pointEnd room (good i l).1 (good i l).2.1 (good i l).2.2
  have asc (i j) (x : i<j) (y : j<m) : T i<T j := by
    have := (lo j y).1
    have := jump room wt (by unfold F;omega : F i<F j) (good i (by omega)).2.2
    unfold T; unfold point at *;omega
  have f (k) (l : k≤m) : k≤cnt t (ends (leanStripe w a b t)) := by
      have h (j) (p : j<m) : j ≤ cnt (T j) (ends (leanStripe w a b t)) := by
        induction j with
        | zero => omega
        | succ j ih =>
          have a := rankLt (e j (by omega)) (asc j (j+1) (by omega) p)
          specialize ih (by omega)
          unfold T at *;omega
      cases k with
      | zero => omega
      | succ k =>
        have q := (lo k l).2.1
        have := rankLt (e k l) (show T k<t by unfold T;omega)
        have := h k l;unfold T at *;omega
  exact f m (by omega)

theorem leanDiagram (room : seed a b≤w) :
    Diagram w (w+a) (w+b) (leanStripe w a b) := by
  constructor
  · exact fun _ _ e => ⟨e.1,e.2.1⟩
  · rintro t k z ⟨_,_,i,l,u,e⟩ bit left right
    exact ⟨left,right,i,l,by omega,by omega⟩
  intro t h
  have c := census (t:=t) (L:=t-(w+b)) (H:=min t (w+a)) (E:=leanStripe w a b t)
    (by omega) (by omega) (fun _ e => ⟨e.1,e.2.1⟩)
  by_cases z : t<w
  · omega
  have := points room (by omega : w≤t)
  omega

#print axioms leanDiagram

end GridCost
