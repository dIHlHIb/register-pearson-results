import GainPairs
namespace RegisterLimit
variable {N E h k n x y : Nat} {l r : List (Nat → Int)} {q : Nat → Int}
variable {z v w t b a c A D : Int}

theorem intPeak {α : Type} (P : α → Prop) (f : α → Int)
    (m : Int) (h : ∀ x, P x → f x≤m) (x : α) (hx : P x) :
    ∃ y, P y ∧ ∀ z, P z → f z ≤ f y := by
  obtain ⟨i,⟨y,hy,g⟩,best⟩ := RegisterLower.least
    (fun i => ∃ z, P z ∧ i=(m-f z).toNat) _ ⟨x,hx,rfl⟩
  refine ⟨y,hy,fun z hz => ?_⟩
  have := best _ ⟨z,hz,rfl⟩
  have := h y hy
  have := h z hz
  omega

def Peak (N : Nat) (l : List (Nat → Int)) (D A z v : Int) :=
  Pick N l z v ∧ ∀ t w, Pick N l t w → w*D-t*A≤v*D-z*A

theorem hasPeak (e : Limited N l b) (hd : 0<D) (ha : 0≤A) :
    ∃ z v, Peak N l D A z v := by
  obtain ⟨⟨z,v⟩,p,h⟩ := intPeak (α:=Int×Int) (fun r => Pick N l r.1 r.2)
    (fun r => r.2*D-r.1*A) ((N:Int)*l.length*D - (-(2*b*l.length))*A)
    (fun r p => Int.sub_le_sub (Int.mul_le_mul_of_nonneg_right p.vert (by omega))
      (Int.mul_le_mul_of_nonneg_right (p.horiz e).1 ha)) (0,0) (Pick.zero N l)
  exact ⟨_,_,p,fun t w q => h (t,w) q⟩

theorem tailPeak (p : Peak N (q::l) D A z v) :
    ∃ x y t w, x≤N ∧ y≤N ∧ Peak N l D A t w ∧
      Band N q D A (((x:Int)-y)*D-(q x-q y)*A) ∧
      z=q x-q y+t ∧ v=(x:Int)-y+w := by
  obtain ⟨h,r⟩ := p
  cases h with
  | @cons _ _ t w x y hx hy e =>
    refine ⟨_,_,_,_,hx,hy,⟨e,?_⟩,?_,rfl,rfl⟩
    · intro i j u
      have b := r _ _ (Pick.cons hx hy u)
      simp only [Int.add_mul] at b
      omega
    intro i j hi hj
    have b := r _ _ (Pick.cons hi hj e)
    simp only [Int.add_mul,Int.sub_mul] at b ⊢
    omega

def direction (N : Nat) (l : List (Nat → Int)) : Int :=
  (l.map (fun q => q N-q 0)).sum

theorem topPair (N : Nat) (l : List (Nat → Int)) :
    Pick N l (direction N l) ((N:Int)*l.length) := by
  induction l with
  | nil => simpa [direction] using Pick.nil (N:=N)
  | cons q l ih =>
    exact (Pick.cons (q:=q) (Nat.le_refl N) (Nat.zero_le N) ih).move rfl
      (by rw [List.length_cons,Int.natCast_succ,Int.mul_add,Int.mul_one];omega)

theorem peakSplit (e : Limited N l b) (hd : 0<D) (hi : 0≤direction N l) :
    ∃ A z v t w, 0≤A ∧ Peak N l D A z v ∧ z≤0 ∧ Pick N l t w ∧ 0≤t ∧
      v*D-z*A≤w*D-t*A+(t-z) := by
  let M := (N:Int)*l.length
  have m : 0≤M := Int.mul_nonneg (by omega) (by omega)
  have max : 0≤M*D+1 := by have := Int.mul_nonneg m (Int.le_of_lt hd);omega
  let P (j : Nat) := ∃ z v, Peak N l D j z v ∧ z≤0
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
    have a : 0≤t := by
      by_cases h : t≤0
      · have := mn i ⟨_,_,r,h⟩;omega
      omega
    refine ⟨_,_,_,_,_,by omega,p,j,r.1,a,?_⟩
    have := r.2 _ _ p.1
    simp only [Int.natCast_succ,Int.mul_add,Int.mul_one];omega

#print axioms peakSplit
end RegisterLimit
