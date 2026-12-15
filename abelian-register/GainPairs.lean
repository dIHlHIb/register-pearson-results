import GainMix
import RegisterLower
namespace RegisterLimit
variable {N E h k n x y : Nat} {l r : List (Nat → Int)} {q : Nat → Int}
variable {z v w t b a c A D : Int}

inductive Pick (N : Nat) : List (Nat → Int) → Int → Int → Prop
  | nil : Pick N [] 0 0
  | cons {q : Nat → Int} {l : List (Nat → Int)} {z v : Int} {x y : Nat} :
      x≤N → y≤N → Pick N l z v →
      Pick N (q::l) ((q x-q y)+z) (((x:Int)-y)+v)

def Limited (N : Nat) (l : List (Nat → Int)) (b : Int) :=
  0≤b ∧ ∀ q∈l, q 0=0 ∧ ∀ x, x≤N → -b≤q x ∧ q x≤b

theorem Limited.tail (e : Limited N (q::l) b) : Limited N l b :=
  ⟨e.1,fun f h => e.2 f (by simp [h])⟩

theorem Pick.zero (N : Nat) (l : List (Nat → Int)) : Pick N l 0 0 := by
  induction l with
  | nil => exact .nil
  | cons q l ih =>
    simpa using Pick.cons (q:=q) (Nat.zero_le N) (Nat.zero_le N) ih

theorem Pick.vert (p : Pick N l z v) : v≤(N:Int)*l.length := by
  induction p with
  | nil => simp
  | cons _ _ _ ih => rw [List.length_cons,Int.natCast_succ,Int.mul_add,Int.mul_one];omega

theorem Pick.horiz (p : Pick N l z v) (e : Limited N l b) :
    -(2*b*l.length)≤z ∧ z≤2*b*l.length := by
  induction p with
  | nil => simp
  | @cons q l _ _ x y hx hy _ ih =>
    have := ih e.tail
    have a := (e.2 q (by simp)).2 x hx
    have a' := (e.2 q (by simp)).2 y hy
    rw [List.length_cons,Int.natCast_succ,Int.mul_add,Int.mul_one];omega

theorem Pick.move {i j : Int} (p : Pick N l i j) (u : i=z) (r : j=v) : Pick N l z v := by
  rwa [←u,←r]

def Cross (N : Nat) (l : List (Nat → Int)) (z v t w cut b : Int) :=
  ∃ i j, Pick N l i j ∧ Pick N l (z+t-i) (v+w-j) ∧ cut≤i ∧ i≤cut+2*b

theorem Pick.cross (p : Pick N l z v) (s : Pick N l t w) (e : Limited N l b)
    (lo : t≤a) (hi : a≤z) : Cross N l z v t w a b := by
  induction p generalizing t w a with
  | nil =>
    cases s
    have := e.1
    exact ⟨0,0,.nil,by simpa using Pick.nil (N:=N),by omega,by omega⟩
  | @cons q l z v x y hx hy f ih =>
    cases s with
    | @cons _ _ t w i j hi' hj g =>
      have u := (e.2 q (by simp)).2
      have x' := u x hx
      have i' := u i hi'
      have y' := u y hy
      have j' := u j hj
      by_cases k : (q x-q y)+t≤a
      · obtain ⟨d,r,p₁,p₂,h₁,h₂⟩ := ih g e.tail (a:=a-(q x-q y)) (by omega) (by omega)
        refine ⟨_,_,.cons hx hy p₁,?_,by omega,by omega⟩
        exact (Pick.cons (q:=q) hi' hj p₂).move (by omega) (by omega)
      by_cases k' : (q i-q y)+t≤a
      · refine ⟨_,_,.cons hx hy g,?_,by omega,by omega⟩
        exact (Pick.cons (q:=q) hi' hj f).move (by omega) (by omega)
      refine ⟨_,_,.cons hi' hy g,?_,by omega,by omega⟩
      exact (Pick.cons (q:=q) hx hj f).move (by omega) (by omega)

#print axioms Pick.cross
end RegisterLimit
