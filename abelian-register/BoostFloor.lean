import BoostPrice
namespace RegisterLimit
variable {N E h k n x y : Nat} {l r : List (Nat → Int)} {q : Nat → Int}
variable {z v w t b a c A D : Int}
variable {d m : Int}
variable {U Z Y H L K F : Int}

theorem dropLarge (p : Major N l A D Y U) (small : U+1≤(N:Int)*l.length-N*L) :
    (N:Int)*L*D≤(direction N l-Y)*A := by
  have v := p.2.2.1 _ _ (topPair N l)
  have t := Int.mul_le_mul_of_nonneg_right small (Int.le_of_lt p.1)
  rw [Int.sub_mul] at t ⊢
  omega

theorem slopeGain (p : Major N l A D Y U) (small : U+1≤(N:Int)*l.length-N*L)
    (pl : 0<L) (u : direction N l-Y≤K*L)
    (f : 0≤F) (zf : (F+F)*K≤Z) :
    ((N:Int)*F+N*F)*D≤Z*A := by
  have s := dropLarge p small
  have t := Int.mul_le_mul_of_nonneg_right u p.2.1
  rw [Int.mul_right_comm,Int.mul_comm _ L] at s
  rw [Int.mul_comm K L,Int.mul_assoc] at t
  have m : (N:Int)*D≤K*A := Int.le_of_mul_le_mul_left (Int.le_trans s t) pl
  have h := Int.mul_le_mul_of_nonneg_right zf p.2.1
  have a := Int.mul_le_mul_of_nonneg_left m (show 0≤F+F by omega)
  rw [←Int.mul_assoc,Int.mul_comm (F+F) (N:Int),Int.mul_add,
    ←Int.mul_assoc (F+F) K] at a
  exact Int.le_trans a h

theorem firstDirection (N : Nat) (l : List (Nat → Int)) : direction N l≤spend N l := by
  induction l with
  | nil => simp [direction,spend,caps]
  | cons q l ih =>
    change q N-q 0+direction N l≤max 0 (q N-q 0)+spend N l;omega

theorem pricedBound (p : Major N l A D Z U) (e : spend N l≤E)
    (gain : ((N:Int)*F+N*F)*D≤Z*A) (f : 0≤F) : frontier N l.length E+N*F≤U := by
  obtain ⟨h,hp,hn,c⟩ := p.2.2.2
  have a : frontier N l.length E≤cost N h (caps N l) := by
    apply frontierIff.mp
    refine ⟨h,_,hp,hn,by simp [caps],?_,e,Int.le_refl _⟩
    intro i hi
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hi
    unfold cap;omega
  have v := Int.mul_nonneg (show 0≤(N:Int) by omega) f
  by_cases k : U<frontier N l.length E+N*F
  · have t := Int.mul_le_mul_of_nonneg_right
      (show U+1≤cost N h (caps N l)+(N*F+N*F) by omega) (Int.le_of_lt p.1)
    rw [Int.add_mul (cost _ _ _)] at t
    omega
  omega

theorem halfGain (p : Major N l A D Y U) (u : Z≤Y-(direction N l-Y))
    (gain : ((N:Int)*F+N*F)*D≤Z*A) :
    ((N:Int)*l.length)+2*((N:Int)*F) < 2*(U+1) := by
  have h := p.2.2.1 _ _ (Pick.zero N l)
  rw [Int.zero_mul,Int.zero_mul] at h
  have t := p.2.2.1 _ _ (topPair N l)
  have v := Int.mul_le_mul_of_nonneg_right u p.2.1
  rw [Int.sub_mul,Int.sub_mul] at v
  by_cases j : 2*(U+1)≤(N:Int)*l.length+2*((N:Int)*F)
  · have w := Int.mul_le_mul_of_nonneg_right j (Int.le_of_lt p.1)
    rw [Int.mul_assoc,Int.add_mul ((N:Int)*l.length),Int.mul_assoc 2] at w
    rw [Int.add_mul] at gain;omega
  omega
#print axioms slopeGain
#print axioms halfGain
end RegisterLimit
