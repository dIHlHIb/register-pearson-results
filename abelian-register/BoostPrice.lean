import ExponentBatch
namespace RegisterLimit
variable {N E h k n x y : Nat} {l r : List (Nat → Int)} {q : Nat → Int}
variable {z v w t b a c A D : Int}
variable {d m : Int}
variable {U Z Y H L K F : Int}

def LimitAt (N : Nat) (l : List (Nat → Int)) (b Z U : Int) :=
  ∀ i j, Pick N l i j → -2*b≤i-Z → i-Z≤2*b → j≤U

def Major (N : Nat) (l : List (Nat → Int)) (A D Z U : Int) :=
  0<D ∧ 0≤A ∧
    (∀ z v, Pick N l z v → v*D-z*A+Z*A < (U+1)*D) ∧
    ∃ h, 1≤h ∧ h≤N+1 ∧ cost N h (caps N l)*D+Z*A < (U+1)*D

theorem peakTarget (e : Limited N l b) (hd : 0<D) (hZ : 0≤Z) (hi : Z≤direction N l) :
    ∃ A z v t w, 0≤A ∧ Peak N l D A z v ∧ z≤Z ∧ Pick N l t w ∧ Z≤t ∧
      v*D-z*A≤w*D-t*A+(t-z) := by
  let M := (N:Int)*l.length
  have m : 0≤M := Int.mul_nonneg (by omega) (by omega)
  have max : 0≤M*D+1 := by have := Int.mul_nonneg m (Int.le_of_lt hd);omega
  let P (j : Nat) := ∃ z v, Peak N l D j z v ∧ z≤Z
  have ready : P (M*D+1).toNat := by
    obtain ⟨z,v,p⟩ := hasPeak e hd max
    unfold P
    rw [Int.toNat_of_nonneg max]
    refine ⟨_,_,p,?_⟩
    have a := p.2 _ _ (Pick.zero N l)
    rw [Int.zero_mul,Int.zero_mul] at a
    have t := Int.mul_le_mul_of_nonneg_right p.1.vert (Int.le_of_lt hd)
    by_cases j : 1≤z
    · have u := Int.mul_le_mul_of_nonneg_right j max
      rw [Int.one_mul] at u; unfold M at *; omega
    omega
  obtain ⟨i,⟨z,v,p,j⟩,mn⟩ := RegisterLower.least P _ ready
  cases i with
  | zero =>
    refine ⟨_,_,_,_,_,by omega,p,j,topPair N l,hi,?_⟩
    have := Int.mul_le_mul_of_nonneg_right p.1.vert (Int.le_of_lt hd)
    simp only [Int.natCast_zero,Int.mul_zero];omega
  | succ i =>
    obtain ⟨t,w,r⟩ := hasPeak e hd (show (0:Int)≤i by omega)
    have a : Z≤t := by
      by_cases h : t≤Z
      · have := mn i ⟨_,_,r,h⟩;omega
      omega
    refine ⟨_,_,_,_,_,by omega,p,j,r.1,a,?_⟩
    have := r.2 _ _ p.1
    simp only [Int.natCast_succ,Int.mul_add,Int.mul_one];omega


theorem pricing (e : Limited N l b) (hz : 0≤Z) (hi : Z≤direction N l)
    (hit : LimitAt N l b Z U) : ∃ A D, Major N l A D Z U := by
  let M := 2*b*l.length
  let D := M+M+1
  have a := Int.mul_nonneg (show 0≤2*b by have := e.1;omega) (show 0≤(l.length:Int) by omega)
  have hd : 0<D := by unfold D M;omega
  obtain ⟨A,z,v,t,w,ha,p,h,r,ht,u⟩ := peakTarget e hd hz hi
  obtain ⟨i,j,best,s,il,iu⟩ := r.cross p.1 e h ht
  obtain ⟨g,hp,hn,bound⟩ := slopeBound p hd ha
  have d := p.2 _ _ s
  simp only [Int.sub_mul,Int.add_mul] at d
  have c := Int.mul_le_mul_of_nonneg_right il ha
  have z' := (p.1.horiz e).1
  have t' := (r.horiz e).2
  have m : t-z<D := by unfold D M;omega
  have lim := hit i j best (by omega) (by omega)
  have v' := Int.mul_le_mul_of_nonneg_right lim (Int.le_of_lt hd)
  refine ⟨_,_,hd,ha,?_,g,hp,hn,?_⟩
  · intro x y f
    have := p.2 _ _ f
    rw [Int.add_mul U,Int.one_mul];omega
  rw [Int.add_mul U,Int.one_mul];omega

#print axioms pricing
end RegisterLimit
