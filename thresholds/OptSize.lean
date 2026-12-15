import Exact
import SizeLower
namespace GridCost
variable {w : Nat}
variable {A B t i j k a b u v : Nat}
variable {E : Nat → Nat → Prop}

theorem slim (room : seed a b≤w) :
    Slim (w+a) (w+b) (leanStripe w a b) (save w a b) := by
  intro t u
  unfold save band
  by_cases early : t<w
  · by_cases first : seed a b≤t
    · have pos : 1≤seed a b := by unfold seed;omega
      have e : ends (leanStripe w a b t) (t-seed a b) := by
        refine ⟨⟨by omega,by omega,0,by omega,.inl ⟨rfl,first⟩,by simp⟩,?_⟩
        rintro ⟨_,_,i,_,p,r⟩
        have : i=0 := by omega
        subst i;simp at r;omega
      have := rankLt e (by omega : t-seed a b<t)
      rw [if_pos first];omega
    rw [if_neg first];omega
  rw [if_pos (by omega : seed a b≤t)]
  have := points room (by omega : w≤t)
  by_cases late : w+a+b<t
  · have e : ends (leanStripe w a b t) (w+a-1) := by
      have d : a*(b+1)+1=seed a b := by simp [seed,Nat.mul_add]
      refine ⟨⟨by omega,by omega,a,by omega,.inr ⟨by omega,by omega⟩,by omega⟩,?_⟩
      intro x;have := x.2.1;omega
    have := rankLt e (by omega : w+a-1<t);omega
  omega

variable [NeZero w]

theorem attainable {c : Nat} (ww : 2≤c) (room : seed a b≤c) (cw : c≤w) :
    ∃ s : List (Gate w), s.length+2=c+a+(c+b) ∧
      size s≤(c+a)*(c+b)+a ∧ Solves s (c+a) (c+b) := by
  let n := c+a+(c+b)-2
  have eq : n+2=c+a+(c+b) := by unfold n;omega
  have d := leanDiagram room
  have wide : Diagram w (c+a) (c+b) (leanStripe c a b) :=
    ⟨d.edge,d.step,fun t l => Nat.le_trans (d.fits t l) cw⟩
  obtain ⟨s,l,z,h⟩ := slimCompile (slim room) wide eq (by omega) (by omega)
  rw [savings, bandFull (by omega : a+b≤n+1-c)] at z
  unfold seed at *
  exact ⟨s,by omega,by omega,h⟩

theorem best (ij : i≤j) (ok : Feasible w i j) :
    ∃ s : List (Gate w), s.length=i+j+2 ∧
      size s=(i+2)*(j+2)+(i+2-w) ∧ Solves s (i+2) (j+2) := by
  have ww := oneImpossible ok
  have room := (sortedExact ij).mp ok
  let c := min w (i+2)
  have r : seed (i+2-w) (j+2-c) ≤ c := by
    unfold seed c
    by_cases e : w≤i+2
    · rw [Nat.min_eq_left e];exact room
    rw [show i+2-w=0 by omega,Nat.zero_mul];omega
  obtain ⟨s,l,z,h⟩ := attainable
    (by unfold c;omega : 2≤c) r (by unfold c;omega : c≤w)
  rw [show c+(i+2-w)=i+2 by unfold c;omega,show c+(j+2-c)=j+2 by unfold c;omega] at z h
  have := sizeLower h (by omega) (by omega) (by unfold c at *;omega)
  exact ⟨s,by unfold c at *;omega,by omega,h⟩

#print axioms attainable
#print axioms best

end GridCost
