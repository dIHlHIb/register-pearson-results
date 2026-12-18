import Toll
import Unwrap
import ResidueGap
namespace RegisterLimit.Readout.Cut
open RegisterLimit.Weighted RegisterLimit.Binary
variable {s t u v : List Row} {f g : Row} {x y a d z M w r : Int} {b c : Bool}
variable {n m k i j Q : Nat}

theorem unitBlock {P : Int} (h : Few f n) (k : 5≤n) (l : 38≤m)
    (u : ∀ i, i<n → i*m≤255) (r : (P=50 ∧ m≤47) ∨ (P=51 ∧ m≤50))
    (big : 64≤Q) (p : Toll Q f 1 P 52 b (m-1)) : False := by
  have D (i j : Nat) (x : i≤255) (y : j≤255) (e : color f b i=color f b j) (d : Int)
      (v : (f.m i-f.m j)%(16*(Q:Int))=d%(16*(Q:Int))) (a : -7≤d) (w : d≤(8*(Q:Int))) :
      (if 0≤d then P*d else 52*d)≤(i:Int)-j+((m:Int)-1) :=
    p _ _ x y d a (by omega) (by simpa using v) (colorWire (Q:=Q) e v)
  have Y := unwrap f.m (fun i => (color f b i).toNat) (L:=(16*(Q:Int))) (by omega)
    (by
      intro i j x y e z a v w
      have E := (show ∀ a b : Bool, a.toNat=b.toNat → a=b by decide) _ _ e
      have H := D i j x y E z a (by omega) (by omega)
      rw [if_pos v] at H
      rcases r with ⟨rfl,_⟩|⟨rfl,_⟩ <;> omega)
  obtain ⟨q,A,B⟩ := Y
  have S (i j : Nat) (x : i≤255) (y : j≤255) (e : color f b i=color f b j) :
      (if 0≤q i-q j then P*(q i-q j) else 52*(q i-q j))≤(i:Int)-j+((m:Int)-1) := by
    obtain ⟨a,v,w⟩ := B _ _ x y (congrArg Bool.toNat e)
    exact D i j x y e _ a (by omega) (by omega)
  have Z : Few ⟨q,color f b⟩ n := by
    apply h.trace
    intro i j x y a c
    have E : color f b i=color f b j := by simp [color,a,c]
    exact ⟨A _ _ x y (congrArg Bool.toNat E) a,E⟩
  apply noTight Z _ k l u
  constructor
  · intro i j x y a c
    change q i=q j at a
    have v := S j i y x (Eq.symm c);rw [a] at v;simp at v;omega
  · intro i j x y a c d
    change q i=q j
    have v := S i j x y a;have w := S j i y x (Eq.symm a)
    rcases r with ⟨rfl,_⟩|⟨rfl,_⟩ <;> split at v <;> split at w <;> omega
  · intro i j x y a c d
    change q i≤q j+1
    have v := S i j x y a
    rcases r with ⟨rfl,_⟩|⟨rfl,_⟩ <;> split at v <;> omega
  · intro i j x y a c
    change q i≤q j+2 at c
    have v := S j i y x (Eq.symm a)
    rcases r with ⟨rfl,_⟩|⟨rfl,_⟩ <;> split at v <;> omega

theorem doubleBlock (h : Few f 6) (big : 64≤Q) (p : Toll Q f 2 102 102 b 49) : False := by
  have D (i j : Nat) (x : i≤255) (y : j≤255) (e : hue f b i=hue f b j) (d : Int)
      (v : (f.m i/2-f.m j/2)%(8*(Q:Int))=d%(8*(Q:Int))) (a : -7≤d) (w : d≤4*(Q:Int)) :
      102*d≤(i:Int)-j+49 := by
    obtain ⟨k,l⟩ := hueWire (Q:=Q) e v
    simpa using p _ _ x y d a (by omega) k l
  obtain ⟨q,A,B⟩ := unwrap (fun i => f.m i/2) (hue f b) (L:=(8*(Q:Int))) (by omega)
    (by
      intro i j x y e z a v w
      have := D i j x y e z a (by omega) (by omega)
      omega)
  obtain ⟨l,u,m⟩ := h
  refine residueGap ⟨fun i => 2*q i,f.bit⟩ (hue f b) l ?_ u ?_ ?_
  · intro i _
    unfold hue
    have := (show ∀ b : Bool, b.toNat≤1 by decide) (xor (f.bit i) (wire b (f.m i/2)))
    omega
  · intro i j x y e
    obtain ⟨a,c⟩ := m _ _ x y e
    have E : hue f b i=hue f b j := by simp [hue,a,c]
    exact ⟨E,congrArg (fun z => 2*z) (A _ _ x y E (by simp [a]))⟩
  intro i j x y e
  obtain ⟨a,v,w⟩ := B j i y x e.symm
  have := D j i y x e.symm _ a (by omega) (by omega)
  dsimp only;omega

#print axioms unitBlock
#print axioms doubleBlock
end RegisterLimit.Readout.Cut
