import BoostBinary
namespace RegisterLimit
variable {N E h k n x y : Nat} {l r : List (Nat → Int)} {q : Nat → Int}
variable {z v w t b a c A D : Int}
variable {d m : Int}
variable {U Z Y H L K F : Int}

def Movable (N E : Nat) (l : List (Nat → Int)) (b Z U : Int) :=
  ∀ k : Int, LimitAt N l b (k*E) U ∧ LimitAt N l b (k*E+Z) U ∧ LimitAt N l b (k*E-Z) U

theorem lastTarget (m : Movable N E l b Z U) (hz : 0≤Z) (tiny : 5*Z≤E)
    (he : 0<E) (high : (E:Int)-Z≤direction N l) :
    ∃ Y, LimitAt N l b Y U ∧ 0≤Y ∧ Y≤direction N l ∧
      Z≤Y-(direction N l-Y) ∧ direction N l-Y+2*Z≤E := by
  let u := direction N l
  let k := u/E
  let r := u%E
  have div : k*E+r=direction N l := by rw [Int.mul_comm];exact Int.ediv_add_emod _ _
  have l₁ : 0≤r := Int.emod_nonneg _ (by omega)
  have l₂ : r<E := by
    have a := Int.emod_lt u (show (E:Int)≠0 by omega)
    rw [Int.natAbs_ofNat] at a;exact a
  by_cases d : (E:Int)-Z≤r
  · have f := (m (k+1)).2.2
    rw [Int.add_mul,Int.one_mul] at f
    exact ⟨_,f,by omega,by omega,by omega,by omega⟩
  have p : 0<k*E := by omega
  have v : 1≤k := by
    by_cases h : k≤0
    · have a := Int.mul_le_mul_of_nonneg_right h (show 0≤(E:Int) by omega)
      rw [Int.zero_mul] at a;omega
    omega
  have j := Int.mul_le_mul_of_nonneg_right v (show 0≤(E:Int) by omega)
  rw [Int.one_mul] at j
  by_cases h : r<Z
  · exact ⟨_,(m k).2.2,by omega,by omega,by omega,by omega⟩
  exact ⟨_,(m k).2.1,by omega,by omega,by omega,by omega⟩

theorem boostHigh (m : Movable N E l b Z U) (e : Limited N l b)
    (small : U+1≤(N:Int)*l.length-N*L) (pl : 0<L) (le : (E:Int)≤K*L ∨ direction N l≤K*L)
    (hz : 0≤Z) (tiny : 5*Z≤E) (he : 0<E) (f : 0≤F) (w : F≤Z)
    (zf : (F+F)*K≤Z) (high : (E:Int)-Z≤direction N l) :
    frontier N l.length E+N*F≤U := by
  obtain ⟨Y,lim,p,q,d,r⟩ := lastTarget m hz tiny he high
  obtain ⟨A,D,j⟩ := pricing e p q lim
  have g := slopeGain j small pl (by omega : direction N l-Y≤K*L) f zf
  apply binaryUpgrade _ (halfGain j d g)
  obtain ⟨a,c,u,h⟩ := halfMoves e
  obtain ⟨i,v,x,t,_,b₁,_,i₁,i₂,i₃⟩ := u.part e.1 (a:=direction N l-Y) (by omega) (by omega)
  have := lim _ _ t (by omega) (by omega)
  exact Int.le_trans (shortDrop (n:=l.length) (E:=E) (v:=x) N f w (by omega))
    (by omega)
#print axioms boostHigh
theorem boostCross (m : Movable N E l b Z U) (e : Limited N l b)
    (small : U+1≤(N:Int)*l.length-N*L) (pl : 0<L) (le : (E:Int)≤K*L ∨ direction N l≤K*L)
    (hz : 0≤Z) (f : 0≤F) (w : F≤Z) (zf : (F+F)*K≤Z)
    (hi : Z≤direction N l) (low : direction N l<(E:Int)-Z) :
    frontier N l.length E+N*F≤U := by
  have hit := (m 0).2.1
  rw [Int.zero_mul,Int.zero_add] at hit
  obtain ⟨A,D,q⟩ := pricing e hz hi hit
  have g := slopeGain q small pl (by omega : direction N l-Z≤K*L) f zf
  by_cases a : spend N l≤(E:Int)-Z
  · exact pricedBound q (by omega : spend N l≤E) g f
  obtain ⟨v,d,r,p,t,s,u⟩ := bothMoves e
  obtain ⟨i,j,c,h,_,r₁,_,j₁,j₂,j₃⟩ := p.part e.1 (a:=direction N l-Z) (by omega) (by omega)
  have hj := hit _ _ h (by omega) (by omega)
  obtain ⟨x,y,z,h',_,k₁,k₂,v₁,v₂,v₃⟩ := t.part e.1 (a:=(E:Int)-Z-direction N l)
    (by omega) (by omega)
  rw [flipDirection] at v₁ v₂
  rw [show (flipRows l).length=l.length by simp [flipRows]] at v₃
  have xy := h'.flip
  rw [flipTwice] at xy
  have top := (m 1).2.2
  rw [Int.one_mul] at top
  have hy := top _ _ xy (by omega) (by omega)
  apply binaryUpgrade
  · by_cases h : c≤z
    · exact Int.le_trans (shortCounts (n:=l.length) (E:=E) (v:=c) N f w (by omega)) (by omega)
    exact Int.le_trans (shortCounts (n:=l.length) (E:=E) (v:=z) N f w (by omega)) (by omega)
  have b₁ := lowHalf q g p
  have o := Int.mul_le_mul_of_nonneg_left (show v+z≤l.length by omega)
    (show 0≤(N:Int) by omega)
  rw [Int.mul_add] at o;omega

theorem boost (m : Movable N E l b Z U) (e : Limited N l b)
    (small : U+1≤(N:Int)*l.length-N*L) (pl : 0<L) (le : (E:Int)≤K*L ∨ direction N l≤K*L)
    (hz : 0≤Z) (tiny : 5*Z≤E) (he : 0<E) (f : 0≤F) (w : F≤Z)
    (zf : (F+F)*K≤Z) (hi : Z≤direction N l) :
    frontier N l.length E+N*F≤U := by
  by_cases z : (E:Int)-Z≤direction N l
  · exact boostHigh m e small pl le hz tiny he f w zf z
  exact boostCross m e small pl le hz f w zf hi (by omega)
#print axioms boost
end RegisterLimit
