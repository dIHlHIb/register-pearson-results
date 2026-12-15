import BoostRare
namespace RegisterLimit
open UniqueSum UniqueSum.Group
open RegisterLower (rightZero cancel)
open Slope (mul mul_add cancelR delta delta_spec delta_eq)
variable {G : Type} [Group G] {S : G → Prop} {u j k : Nat} {g x y : G}
variable {r l w : List (Nat → G)} {N E n D : Nat} {f : Nat → G}
variable {q : G → Int} {a b Z U z : Int} {t c m d L K : Nat}

def Strict (S : G → Prop) (q : G → Int) (L : Nat) :=
  Centered S ∧ (∀ y, S y → q (-y)= -q y) ∧
    ∀ z, Track S q 0 z → 0<z → (L:Int)<z

theorem bankClip (o : Safe N D (l++w++r)) (ok : BankOk N E l r q b) :
    Clip N (labels q l) b (expense N D w.length r.length) E := by
  intro k
  exact (shiftWindow o ok (Cash.zero N w) .nil k).1

theorem fromLoop (o : Safe N D (l++w++r)) (ok : BankOk N E l r q b)
    (hi : 0≤direction N (labels q l))
    (small : expense N D w.length r.length < (N:Int)*(labels q l).length-(N:Int)*L) :
    Strict (alphabet N l) q L := by
  have p := ok.choose_spec.1
  refine ⟨letters _ _,p.2.2.1,?_⟩
  intro z t hz
  have h : Clip N (labels q l) b (expense N D w.length r.length) z := by
    intro j
    have c := t.times (letters _ _) p.2.2.1 j
    rw [shiftZ] at c
    have d := applyShift o ok (Cash.zero N w) c 0
    rwa [Int.zero_mul,Int.zero_add] at d
  exact notShort (controls p) h small hi hz

theorem Strict.equal (p : Strict S q L) (t : Track S q x a) (u : Track S q x z)
    (l : a-z≤L) (r : z-a≤L) : a=z := by
  have d := t.join (u.opp p.1 p.2.1)
  have e := u.join (t.opp p.1 p.2.1)
  rw [opposite] at d e
  have := p.2.2 _ d
  have := p.2.2 _ e
  omega

theorem Strict.lane (p : Strict S q L) (hg : S g) (pos : 0<q g) (top : q g≤K)
    (bound : m*K≤L) (hi : j≤m) (hj : k≤m) (hx : S x) (hy : S y) (eq : q x=q y)
    (e : x+mul g j=y+mul g k) : x=y ∧ j=k := by
  have u (x : G) (h : S x) (i : Nat) : Track S q (x+mul g i) (q x+i*q g) := by
    have a := (Track.one hg).times p.1 p.2.1 i
    rw [shiftN] at a
    exact (Track.one h).join a
  have a := u x hx j; rw [e] at a
  have v (i : Nat) (hi : i≤m) : 0≤(i:Int)*q g ∧ (i:Int)*q g≤L := by
    have h := Int.mul_le_mul_of_nonneg_left top (show 0≤(i:Int) by omega)
    have b' := Nat.le_trans (Nat.mul_le_mul_right K hi) bound
    have z : (i:Int)*K≤L := by rw [←Int.natCast_mul];omega
    exact ⟨Int.mul_nonneg (by omega) (by omega),by omega⟩
  have j' := v j hi;have k' := v k hj
  have t := p.equal a (u y hy k) (by omega) (by omega)
  have d : (j:Int)*q g=(k:Int)*q g := by omega
  rw [Int.mul_comm,Int.mul_comm (k:Int)] at d
  have o : j=k := Int.ofNat_inj.mp (Int.eq_of_mul_eq_mul_left (by omega) d)
  subst k
  exact ⟨cancelR _ _ _ e,rfl⟩

theorem Strict.order (p : Strict S q L) (hg : S g) (pos : 0<q g) (top : q g≤K)
    (bound : m*K≤L) : Distinct g (m+1) := by
  intro i j a d e
  exact (p.lane hg pos top bound (by omega : i≤m) (by omega : j≤m) hg hg rfl
    (by rw [e])).2
#print axioms Strict.order
#print axioms fromLoop
end RegisterLimit
