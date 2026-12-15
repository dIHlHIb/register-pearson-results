import BoostFloor
namespace RegisterLimit
variable {N E h k n x y : Nat} {l r : List (Nat → Int)} {q : Nat → Int}
variable {z v w t b a c A D : Int}
variable {d m : Int}
variable {U Z Y H L K F : Int}

theorem Moves.all (p : Moves N b c l d m) (hc : c=N) :
    ∃ i j, Pick N l i j ∧ i=direction N l-d ∧ (N:Int)*l.length-N*m≤j := by
  induction p with
  | nil => exact ⟨_,_,.nil,by simp [direction],by simp⟩
  | @skip q l _ _ _ ih =>
    obtain ⟨i,j,t,eq,h⟩ := ih
    refine ⟨_,_,.cons (Nat.le_refl N) (Nat.zero_le N) t,?_,?_⟩
    all_goals simp only [direction,List.map_cons,List.sum_cons,List.length_cons,Int.natCast_succ,
      Int.mul_add,Int.mul_one] at *;omega
  | @take q l _ _ _ x y hx hy _ _ _ _ _ ih =>
    obtain ⟨i,j,t,eq,h⟩ := ih
    refine ⟨_,_,.cons hx hy t,?_,?_⟩
    all_goals simp only [direction,List.map_cons,List.sum_cons,List.length_cons,Int.natCast_succ,
      Int.mul_add,Int.mul_one] at *;omega

theorem lowHalf (p : Major N l A D Z U) (gain : ((N:Int)*F+N*F)*D≤Z*A)
    (a : Moves N b N l (spend N l) m) :
    (N:Int)*l.length-N*m+2*(N*F)≤U := by
  obtain ⟨i,j,t,eq,h⟩ := a.all rfl
  have x := firstDirection N l
  have u := p.2.2.1 _ _ t
  have z := Int.mul_le_mul_of_nonneg_right (show i≤0 by omega) p.2.1
  rw [Int.zero_mul] at z
  by_cases k : U<(N:Int)*l.length-N*m+2*(N*F)
  · have w := Int.mul_le_mul_of_nonneg_right (show U+1≤j+(N*F+N*F) by omega) (Int.le_of_lt p.1)
    rw [Int.add_mul j] at w;omega
  omega

theorem binaryUpgrade (p : (N:Int)*l.length-saving N*(E:Int)+N*F≤U)
    (q : (N:Int)*l.length+2*(N*F)<2*(U+1)) : frontier N l.length E+N*F≤U := by
  have v := frontierIff.mp (binaryPlan N E l.length)
  by_cases le : E≤l.length
  · rw [binaryCost,Nat.min_eq_left le] at v
    omega
  rw [binaryCost,Nat.min_eq_right (by omega)] at v
  have a := Int.mul_le_mul_of_nonneg_right (show (N:Int)≤saving N+saving N by unfold saving;omega)
    (show 0≤(l.length:Int) by omega)
  rw [Int.add_mul] at a;omega

theorem shortDrop (N : Nat) (s : 0≤F) (le : F≤Z) (h : v+2*Z≤E) :
    (N:Int)*n-saving N*(E:Int)+N*F ≤ N*(n:Int)-saving N*v := by
  have t := Int.mul_le_mul_of_nonneg_left (show v+(F+F)≤E by omega)
    (show 0≤saving N by unfold saving;omega)
  have a := Int.mul_le_mul_of_nonneg_right (show (N:Int)≤saving N+saving N by unfold saving;omega) s
  rw [Int.mul_add,Int.mul_add] at t
  rw [Int.add_mul] at a;omega

theorem shortCounts (N : Nat) (s : 0≤F) (le : F≤Z) (h : v+v+2*Z≤E) :
    (N:Int)*n-saving N*(E:Int)+N*F ≤ N*(n:Int)-N*v := by
  have t := Int.mul_le_mul_of_nonneg_left (show v+v+(F+F)≤E by omega) (show 0≤(N:Int) by omega)
  have a := Int.mul_le_mul_of_nonneg_right (show (N:Int)≤saving N+saving N by unfold saving;omega)
    (show 0≤(E:Int) by omega)
  have := Int.mul_nonneg (show 0≤(N:Int) by omega) s
  rw [Int.mul_add,Int.mul_add,Int.mul_add] at t
  rw [Int.add_mul] at a;omega

#print axioms lowHalf
#print axioms binaryUpgrade
end RegisterLimit
